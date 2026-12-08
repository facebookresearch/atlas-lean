#!/usr/bin/env python3
"""Independent checks of the worked examples and exercise answers in this course.

Standard library only. Run from any directory:

    python3 docs/teaching/algorithms-for-econcs/check_exercises.py

Every assertion below recomputes an answer stated in the course notes by brute
force or exact rational arithmetic. It re-implements the encodings and
algorithms from their written definitions; it does not import or run Lean, and
a passing run is evidence about the notes, not a proof about any Lean
declaration.
"""

from fractions import Fraction as F
from itertools import combinations, product
import math

checks = 0


def ok(cond, label):
    global checks
    if not cond:
        raise AssertionError(label)
    checks += 1


# ---------------------------------------------------------------- encodings
def encode_nat(n):
    """Binary, least significant bit first, empty for 0 (no trailing 0 bit)."""
    out = []
    while n:
        out.append(n % 2 == 1)
        n //= 2
    return out


def decode_nat(bits):
    return sum(1 << i for i, b in enumerate(bits) if b)


def delimit(bits):
    out = []
    for b in bits:
        out += [True, b]
    return out + [False]


def undelimit(word):
    payload, i = [], 0
    while i < len(word):
        if not word[i]:
            return payload, word[i + 1:]
        if i + 1 >= len(word):
            return None
        payload.append(word[i + 1])
        i += 2
    return None


def decode_nat_prefix(word):
    r = undelimit(word)
    if r is None:
        return None
    bits, rest = r
    n = decode_nat(bits)
    return (n, rest) if encode_nat(n) == bits else None


def encode_ss(nums, t):
    out = delimit(encode_nat(t))
    for a in nums:
        out += delimit(encode_nat(a))
    return out


def decode_ss(word):
    r = decode_nat_prefix(word)
    if r is None:
        return None
    t, rest = r
    nums = []
    while rest:
        r = decode_nat_prefix(rest)
        if r is None:
            return None
        a, rest = r
        nums.append(a)
    return nums, t


def pick(nums, mask):
    return [a for i, a in enumerate(nums) if i < len(mask) and mask[i]]


def ss_check(word, mask):
    d = decode_ss(word)
    return d is not None and sum(pick(d[0], mask)) == d[1]


def subset_sum_dec(word):
    d = decode_ss(word)
    if d is None:
        return False
    nums, t = d
    return any(sum(pick(nums, m)) == t for m in product([False, True], repeat=len(nums)))


def bits(s):
    return [c == "1" for c in s]


def show(word):
    return "".join("1" if b else "0" for b in word)


# Week 1: succinct repeated-bit descriptions.
def describe(b, n):
    return [b] + delimit(encode_nat(n))


def expand(desc):
    b, rest = desc[0], desc[1:]
    n, tail = decode_nat_prefix(rest)
    assert tail == []
    return [b] * n


ok(encode_nat(8) == bits("0001"), "8 is 0001 LSB first")
ok(expand(describe(True, 8)) == [True] * 8, "count 8 expands to eight bits")
ok(show(describe(True, 8)) == "1101010110", "description of eight ones")
ok(expand(describe(False, 0)) == [], "count 0 expands to the empty word")
ok(describe(False, 0) == [False, False], "description of the empty word has length 2")
ok(len(describe(True, 1)) == 4 and len(expand(describe(True, 1))) == 1, "length not preserved (n=1)")
for k in range(0, 12):
    ok(len(describe(True, 2 ** k)) == 2 * k + 4, f"framed length of 2^{k}")
    ok(len(expand(describe(True, 2 ** k))) == 2 ** k, f"expansion length 2^{k}")
# Counting: fewer than 2^L descriptions of length < L.
for L in range(1, 12):
    ok(sum(2 ** j for j in range(L)) == 2 ** L - 1, "pigeonhole count")
    for c in range(1, L + 2):
        ok(sum(2 ** j for j in range(max(L + 1 - c, 0))) < 2 ** (L + 1 - c) if L + 1 - c >= 0 else True,
           "fewer than 2^(L+1-c) descriptions of length at most L-c")

# Weeks 2-3: SUBSET-SUM words.
w33_6 = encode_ss([3, 3], 6)
ok(show(delimit(encode_nat(6))) == "1011110", "block of 6")
ok(show(delimit(encode_nat(3))) == "11110", "block of 3")
ok(show(w33_6) == "1011110" + "11110" + "11110", "encodeSS [3,3] 6")
ok(len(w33_6) == 17, "length 17")
ok(ss_check(w33_6, [True, True]), "mask 11 accepted")
ok(not ss_check(w33_6, [True, False]) and not ss_check(w33_6, [True]), "one copy is 3")
ok(subset_sum_dec(w33_6), "[3,3] target 6 yes")
ok(not subset_sum_dec(encode_ss([3], 6)), "one position cannot be reused")
ok(show(encode_ss([], 0)) == "0" and subset_sum_dec(encode_ss([], 0)), "empty instance target 0 is yes")
ok(not subset_sum_dec(encode_ss([], 1)), "no numbers, target 1 is no")
ok(subset_sum_dec(encode_ss([0, 5], 0)), "zero target with numbers")
ok(not subset_sum_dec([]), "empty word rejected")
ok(not subset_sum_dec(bits("1")), "truncated block rejected")
noncanon = bits("1111100")  # payload 110: decodes to 3, but 3 is written 11
ok(undelimit(noncanon) == (bits("110"), []) and decode_nat(bits("110")) == 3, "noncanonical payload")
ok(not subset_sum_dec(noncanon), "noncanonical target rejected")
ok(not subset_sum_dec(encode_ss([3], 3) + [True]), "dangling bit rejected")
ok(subset_sum_dec(encode_ss([3], 3)), "valid yes instance")
# Witness length bound |w| <= |x| for a mask of length |as|.
for nums in ([], [0], [3, 3], [1, 2, 4, 8]):
    ok(len(nums) <= len(encode_ss(nums, 0)), "mask fits under the input length")


# Week 4: dense capacity-indexed table, exact selected-event count.
def dense_time(n_items, capacity):
    return n_items * (capacity + 1) + n_items


def encode_instance(items, capacity):
    """Pair (capacity, item list): framed capacity, then one framed (weight, value) block per item."""
    out = delimit(encode_nat(capacity))
    for w, v in items:
        out += delimit(delimit(encode_nat(w)) + encode_nat(v))
    return out


for k in range(0, 16):
    ok(len(encode_instance([(1, 1)], 2 ** k)) == 2 * k + 12, f"knapsack word length k={k}")
    ok(dense_time(1, 2 ** k) == 2 ** k + 2, f"dense time k={k}")
# No fixed polynomial c*L^d bounds 2^k+2 where L = 2k+12: the ratio grows for d=3.
ratios = [dense_time(1, 2 ** k) / (2 * k + 12) ** 3 for k in (20, 40, 60)]
ok(ratios[0] < ratios[1] < ratios[2] and ratios[2] > 1e6, "exponential in encoded length")


def knap_opt(items, W):
    best = 0
    for r in range(len(items) + 1):
        for S in combinations(range(len(items)), r):
            if sum(items[i][0] for i in S) <= W:
                best = max(best, sum(items[i][1] for i in S))
    return best


for n in range(0, 12):
    ok(len(encode_ss([2 ** j for j in range(n)], 2 ** n - 1)) == n * n + 4 * n + 1, "powers-of-two word length")
ok(knap_opt([(0, 7)], 0) == 7 and dense_time(1, 0) == 2, "capacity 0, zero-weight item")
cap8 = [(3, 4), (4, 5), (5, 7), (2, 3)]
ok(knap_opt(cap8, 8) == 11 and dense_time(4, 8) == 40, "capacity 8 example")


# Week 5: vertex cover scan.
def approx_vc(edges):
    cover, taken = set(), []
    for u, v in edges:
        if u in cover or v in cover:
            continue
        cover |= {u, v}
        taken.append((u, v))
    return cover, taken


def vc_opt(vertices, edges):
    for r in range(len(vertices) + 1):
        for S in combinations(vertices, r):
            if all(u in S or v in S for u, v in edges):
                return r
    raise AssertionError


c, t = approx_vc([(0, 1)])
ok(len(c) == 2 and vc_opt([0, 1], [(0, 1)]) == 1, "one edge: 2 vs 1")
ok(approx_vc([])[0] == set() and vc_opt([0, 1, 2], []) == 0, "empty graph: 0 vs 0")
path = [(0, 1), (1, 2), (2, 3)]
c, t = approx_vc(path)
ok(c == {0, 1, 2, 3} and t == [(0, 1), (2, 3)] and vc_opt(range(4), path) == 2, "path: 4 vs 2, tight")
tri = [(0, 1), (1, 2), (0, 2)]
c, t = approx_vc(tri)
ok(len(c) == 2 and vc_opt(range(3), tri) == 2, "triangle: 2 vs 2")
c, _ = approx_vc([(1, 2), (0, 1), (2, 3)])
ok(len(c) == 2, "path in another order: middle edge first gives an optimal cover")


# Week 6: greedy set packing with sqrt ordering, compared by squares.
def greedy_pack(bundles, key="sqrt"):
    def score(i):
        S, v = bundles[i]
        return (F(v) ** 2 / len(S)) if key == "sqrt" else F(v) / len(S)
    order = sorted(range(len(bundles)), key=lambda i: (-score(i), i))
    used, win = set(), []
    for i in order:
        S, v = bundles[i]
        if not (S & used):
            used |= S
            win.append(i)
    return win


def pack_opt(bundles):
    best = F(0)
    for r in range(len(bundles) + 1):
        for C in combinations(range(len(bundles)), r):
            sets = [bundles[i][0] for i in C]
            if sum(len(s) for s in sets) == len(set().union(*sets)) if sets else True:
                best = max(best, sum(F(bundles[i][1]) for i in C))
    return best


def value(bundles, win):
    return sum(F(bundles[i][1]) for i in win)


B = [({0}, 1), ({1}, 1), ({0, 1}, F(3, 2))]
w = greedy_pack(B)
ok(w == [2] and value(B, w) == F(3, 2) and pack_opt(B) == 2, "union beats singletons in greedy order")
ok(pack_opt(B) ** 2 <= 2 * value(B, w) ** 2, "sqrt(m) bound, m=2")
Bt = [({0}, 1), ({1}, 1), ({0, 1}, 1)]
ok(greedy_pack(Bt) == [0, 1], "union ranks last when its value is 1")
Bd = [({0}, 2), ({1, 2}, 3), ({3}, 0)]
ok(value(Bd, greedy_pack(Bd)) == pack_opt(Bd) == 5, "disjoint input: greedy is optimal")
Bc = [({0, 1, 2, 3}, 3), ({0}, F(6, 5)), ({1}, F(6, 5)), ({2}, F(6, 5))]
ok(greedy_pack(Bc, "sqrt") == [0], "sqrt order takes the big bundle")
ok(greedy_pack(Bc, "card") == [1, 2, 3], "cardinality order takes the singletons")
ok(value(Bc, [0]) == 3 and value(Bc, [1, 2, 3]) == F(18, 5) and pack_opt(Bc) == F(18, 5), "orders differ")
Btie = [({0, 1, 2, 3}, 4), ({0}, 2)]
ok(greedy_pack(Btie) == [0] and greedy_pack(list(reversed(Btie))) == [0], "tie: list position decides")
ok(value(list(reversed(Btie)), [0]) == 2 and pack_opt(Btie) == 4 and 4 ** 2 == 4 * 2 ** 2, "tie: bound is tight")
Bm = [({0, 1, 2, 3}, 4), ({0}, F(11, 10))]
ok(greedy_pack(Bm, "card") == [1] and greedy_pack(Bm, "sqrt") == [0], "cardinality order picks the singleton")
ok(pack_opt(Bm) == 4 and 4 > 2 * F(11, 10), "cardinality order loses more than sqrt(m) = 2")
singles = [({0}, 3), ({0}, 5), ({1}, 2), ({1}, 2), ({2}, 0)]
ok(value(singles, greedy_pack(singles)) == pack_opt(singles) == 7, "singleton bundles: greedy is optimal")
# Exhaustive bound check on all small instances with integer values 0..2, m = 3.
goods = [frozenset(s) for r in (1, 2, 3) for s in combinations(range(3), r)]
for r in (1, 2, 3):
    for C in combinations(goods, r):
        for vals in product(range(3), repeat=r):
            inst = [(set(S), v) for S, v in zip(C, vals)]
            g = value(inst, greedy_pack(inst))
            ok(pack_opt(inst) ** 2 <= 3 * g ** 2, "Lemma 11.10 bound, m=3")
            for rr in range(1, len(inst) + 1):
                for Cp in combinations(range(len(inst)), rr):
                    sets = [inst[i][0] for i in Cp]
                    if sum(len(x) for x in sets) == len(set().union(*sets)):
                        tot = sum(F(inst[i][1]) for i in Cp)
                        ok(tot ** 2 <= sum(len(x) for x in sets) * g ** 2, "sharper size bound")


# Weeks 7-8: fractional and integral density prefix.
def fractional(items, W):
    keep = [i for i, (wt, _) in enumerate(items) if wt <= W]
    order = sorted(keep, key=lambda i: (-F(items[i][1], items[i][0]), i))
    room, val, x = F(W), F(0), {}
    for i in order:
        wt, v = items[i]
        take = min(F(1), room / wt)
        x[i] = take
        val += take * v
        room -= take * wt
        if take < 1:
            break
    return val, x, order


def density_prefix(items, W, preprocess=True):
    idx = [i for i, (wt, _) in enumerate(items) if (wt <= W or not preprocess)]
    order = sorted(idx, key=lambda i: (-F(items[i][1], items[i][0]), i))
    pre, room = [], W
    for i in order:
        if items[i][0] > room:
            break
        pre.append(i)
        room -= items[i][0]
    singles = [i for i in idx if items[i][0] <= W]
    best_single = max(singles, key=lambda i: (items[i][1], -i)) if singles else None
    pv = sum(items[i][1] for i in pre)
    sv = items[best_single][1] if best_single is not None else 0
    return max(pv, sv), pv, sv


ex = [(3, 5), (2, 3), (2, 3)]
fv, x, _ = fractional(ex, 4)
ok(fv == F(13, 2) and knap_opt(ex, 4) == 6, "13/2 vs 6")
ok(density_prefix(ex, 4) == (5, 5, 5), "prefix 5, singleton 5")
ok(2 * 5 >= 6 and 2 * 5 >= F(13, 2), "factor 2 holds")
ok(fractional([(1, 1), (2, 2)], 5)[0] == 3, "no break: everything fits")
ok(fractional([(1, 1), (2, 2)], 0)[0] == 0, "zero capacity")
ok(fractional([(2, 2), (2, 2)], 3)[0] == 3, "tie: value does not depend on the tie order")
ok(fractional([(5, 10)], 4)[0] == 0, "an overweight item is discarded before the fractional fill")
for Wf in (3, 4):
    ok(2 * density_prefix([(1, 2), (Wf, Wf)], Wf)[1] >= Wf, f"prefix alone still within 2 at W={Wf}")
ok(2 * density_prefix([(1, 2), (5, 5)], 5)[1] < 5, "prefix alone fails factor 2 at W=5")
for Wf in range(3, 12):
    r, pv, _ = density_prefix([(1, 2), (Wf, Wf)], Wf)
    ok(pv == 2 and knap_opt([(1, 2), (Wf, Wf)], Wf) == Wf and r == Wf, f"prefix alone loses, W={Wf}")
for nn in (1, 2, 5, 10, 50):
    tight = [(nn + 1, nn + 1), (nn, nn), (nn, nn)]
    r, pv, sv = density_prefix(tight, 2 * nn)
    ok(r == nn + 1 and knap_opt(tight, 2 * nn) == 2 * nn, f"near-tight family n={nn}")
bad = [(5, 100), (1, 1), (1, 1), (1, 1), (1, 1)]
ok(density_prefix(bad, 4, preprocess=False) == (1, 0, 1) and knap_opt(bad, 4) == 4, "overweight first")
ok(density_prefix(bad, 4) == (4, 4, 1), "with preprocessing the prefix takes the four unit items")


# Dual certificate for the fractional fill.
def certificate_ok(items, W):
    fv, x, order = fractional(items, W)
    keep = [i for i, (wt, _) in enumerate(items) if wt <= W]
    broke = [i for i in order if x.get(i, 0) < 1 and i in x]
    rho = F(items[broke[0]][1], items[broke[0]][0]) if broke else F(0)
    z = {i: max(F(0), items[i][1] - rho * items[i][0]) for i in keep}
    return sum(z.values()) + rho * W == fv


for its in ([(3, 5), (2, 3), (2, 3)], [(1, 1), (2, 2)], [(4, 1), (1, 3), (2, 5)], [(2, 2), (2, 2)]):
    for Wc in range(0, 7):
        ok(certificate_ok(its, Wc), "dual certificate value equals the fill")


# Week 9: profit-indexed DP with reconstruction.
def profit_dp(items, W):
    P = sum(v for _, v in items)
    INF = math.inf
    rows = [[0] + [INF] * P]
    for wt, v in items:
        prev = rows[-1]
        rows.append([min(prev[p], prev[p - v] + wt if p >= v else INF) for p in range(P + 1)])
    best = max(p for p in range(P + 1) if rows[-1][p] <= W)
    chosen, p = [], best
    for i in range(len(items), 0, -1):
        if rows[i][p] != rows[i - 1][p]:
            chosen.append(i - 1)
            p -= items[i - 1][1]
    return best, sorted(chosen), rows


best, S, rows = profit_dp([(1, 2), (1, 3)], 5)
ok([rows[-1][p] < math.inf for p in range(6)] == [True, False, True, True, False, True], "profits 1, 4 unreachable")
ok(best == 5 and S == [0, 1], "both items")
best, S, _ = profit_dp([(2, 3), (2, 3)], 2)
ok(best == 3 and len(S) == 1, "duplicate items are separate positions; only one fits")
for its in (cap8, ex, [(0, 2), (3, 0), (1, 1)]):
    for Wd in range(0, 10):
        best, S, _ = profit_dp(its, Wd)
        ok(best == knap_opt(its, Wd) and sum(its[i][0] for i in S) <= Wd and sum(its[i][1] for i in S) == best,
           "profit DP witness")


# Week 10: scaling.
def fptas(items, W, eps):
    keep = [i for i, (wt, _) in enumerate(items) if wt <= W]
    if not keep or max(items[i][1] for i in keep) == 0:
        return [], 0
    n, M = len(keep), max(items[i][1] for i in keep)
    scaled = [(items[i][0], math.floor(F(n * items[i][1]) / (eps * M))) for i in keep]
    _, S, _ = profit_dp(scaled, W)
    chosen = [keep[j] for j in S]
    return chosen, sum(items[i][1] for i in chosen)


inst = [(3, 50), (4, 60), (5, 70), (2, 33), (6, 85)]
ch, val = fptas(inst, 10, F(1, 2))
opt = knap_opt(inst, 10)
ok(sum(inst[i][0] for i in ch) <= 10 and val >= (1 - F(1, 2)) * opt, "eps = 1/2 guarantee")
scaled = [math.floor(F(5 * v) / (F(1, 2) * 85)) for _, v in inst]
ok(scaled == [5, 7, 8, 3, 10] and sum(scaled) <= 5 * 5 / F(1, 2), "scaled profits and the n^2/eps bound")
ok(opt == 153 and val == 145 and opt - val <= F(1, 2) * opt, "this instance: loss 8, within eps * OPT")
# Capstone case A with eps = 1/2: scaled values tie, and the table returns item 0.
ch, val = fptas(ex, 4, F(1, 2))
ok([math.floor(F(3 * v) / (F(1, 2) * 5)) for _, v in ex] == [6, 3, 3], "case A scaled values")
ok(ch == [0] and val == 5 and val >= F(1, 2) * 6, "case A: the scheme returns 5 >= (1 - eps) 6")
ok(dense_time(3, 4) == 18, "case A: the capacity table records 18 events")
ok(len(encode_instance(ex, 4)) == 54, "case A input has 54 bits")
# The Lean scheme scales by N (all items), the book by n (retained items).
ok(math.floor(F(2 * 1) / (F(1, 2) * 1)) == 4 and math.floor(F(1 * 1) / (F(1, 2) * 1)) == 2,
   "heavyLight: rounded profit 4 with N = 2, 2 with n = 1")
tiny = [(1, 1), (1, 1), (1, 1)]
mu = F(1, 2) * 1 / 3
ok(mu < 1 and [math.floor(F(v) / mu) for _, v in tiny] == [6, 6, 6], "scale below 1 enlarges profits")
ok(fptas(tiny, 2, F(1, 2))[1] == 2, "still correct")
# A natural-number scale floor(eps*M/n) = 0 and Lean-style division by zero.
K = math.floor(F(1, 2) * 1 / 3)
ok(K == 0, "natural floor of the scale is 0")
ok([0 for _ in tiny] == [v // K if K else 0 for _, v in tiny], "x / 0 = 0 erases every profit")
# Using an overweight item for M.
big = [(10, 100), (1, 1)]
Mbad, nb = 100, 2
ok(math.floor(F(nb * 1) / (F(1, 2) * Mbad)) == 0, "the only feasible item rounds to profit 0")
ok(knap_opt(big, 5) == 1, "but its optimum is 1")
ok(fptas(big, 5, F(1, 2))[1] == 1, "with the filter the scheme returns 1")


# Week 11: random cut, exact expectation over all assignments.
def cut_weight(edges, x):
    return sum(wt for a, b, wt in edges if x[a] != x[b])


def expected_cut(vertices, edges):
    xs = list(product([0, 1], repeat=len(vertices)))
    return sum(F(cut_weight(edges, dict(zip(vertices, x)))) for x in xs) / len(xs)


def max_cut(vertices, edges):
    return max(cut_weight(edges, dict(zip(vertices, x))) for x in product([0, 1], repeat=len(vertices)))


ok(expected_cut([0, 1], [(0, 1, 5)]) == F(5, 2) and max_cut([0, 1], [(0, 1, 5)]) == 5, "one weighted edge")
ok(expected_cut([0, 1, 2], []) == 0, "empty graph")
T = [(0, 1, 1), (1, 2, 1), (0, 2, 1)]
ok(expected_cut([0, 1, 2], T) == F(3, 2) and max_cut([0, 1, 2], T) == 2, "triangle 3/2 vs 2")
# All-equal bits: marginals fair, every edge uncut.
ok(all(cut_weight(T, {0: b, 1: b, 2: b}) == 0 for b in (0, 1)), "dependent bits cut nothing")
# Unweighted count identity: sum over assignments = 2^(|V|-1) |E| for |V| >= 1.
for nv in range(1, 6):
    V = list(range(nv))
    for E in ([], [(0, nv - 1, 1)] if nv > 1 else [], [(i, j, 1) for i, j in combinations(V, 2)]):
        tot = sum(cut_weight(E, dict(zip(V, x))) for x in product([0, 1], repeat=nv))
        ok(tot == 2 ** (nv - 1) * len(E), "sum_cutCount identity")

# Week 12: correlated copies and Hoeffding.
for n in range(2, 8):
    bound = 2 * math.exp(-2 * n * (1 / 2) ** 2 / 1)
    ok(bound < 1, f"Hoeffding bound below 1 at n={n}")
    # Z_i = Z_1 for all i: |avg - 1/2| = 1/2 with probability 1.
    ok(all(abs(F(sum([z] * n), n) - F(1, 2)) == F(1, 2) for z in (0, 1)), "copies never concentrate")
# Best of r independent random cuts of the triangle: P(all r runs cut 0) = (1/4)^r.
zero_runs = sum(1 for x in product([0, 1], repeat=3) if cut_weight(T, dict(enumerate(x))) == 0)
ok(F(zero_runs, 8) == F(1, 4), "a uniform cut of the triangle is empty with probability 1/4")
caseB = delimit(encode_nat(3)) + [True, True, True]
ok(show(caseB) == "11110111" and len(caseB) == 8, "case B word")
# Best of r independent uniform cuts of the triangle, by exhaustive enumeration of the r-fold product.
for r in (1, 2, 3):
    runs = list(product(product([0, 1], repeat=3), repeat=r))
    allzero = sum(1 for rs in runs if all(cut_weight(T, dict(enumerate(x))) == 0 for x in rs))
    ok(F(allzero, len(runs)) == F(1, 4) ** r, f"best of {r} runs is empty with probability (1/4)^{r}")
atoms = {0: F(1, 100), 100: F(99, 100)}
mean = sum(v * p for v, p in atoms.items())
ok(mean == 99 and min(atoms) == 0 and max(atoms) >= mean, "mean 99, minimum 0, some atom at least the mean")


# Week 13: conditional expectations on the triangle.
def cond_exp(edges, prefix):
    tot = F(0)
    for a, b, wt in edges:
        if a in prefix and b in prefix:
            tot += wt if prefix[a] != prefix[b] else 0
        else:
            tot += F(wt, 2)
    return tot


ok(cond_exp(T, {}) == F(3, 2), "empty prefix 3/2")
ok(cond_exp(T, {0: 0}) == F(3, 2), "after 0: 3/2")
ok(cond_exp(T, {0: 0, 1: 0}) == 1 and cond_exp(T, {0: 0, 1: 1}) == 2, "00 -> 1, 01 -> 2")
ok(cond_exp(T, {0: 0, 1: 1, 2: 0}) == 2 and cond_exp(T, {0: 0, 1: 1, 2: 1}) == 2, "010, 011 certify 2")
# Averaging identity for every prefix of every length on the triangle and on a weighted 4-cycle.
C4 = [(0, 1, 2), (1, 2, 1), (2, 3, 3), (0, 3, 1)]
for G, nv in ((T, 3), (C4, 4)):
    for k in range(nv):
        for pre in product([0, 1], repeat=k):
            p = dict(enumerate(pre))
            ok(cond_exp(G, p) == (cond_exp(G, {**p, k: 0}) + cond_exp(G, {**p, k: 1})) / 2, "averaging")
    # Greedy completion beats the mean.
    p = {}
    for k in range(nv):
        p[k] = 0 if cond_exp(G, {**p, k: 0}) >= cond_exp(G, {**p, k: 1}) else 1
    ok(cut_weight(G, p) >= expected_cut(list(range(nv)), G), "certificate at least the mean")
allcut = [x for x in product([0, 1], repeat=3) if cut_weight(T, dict(enumerate(x))) == 3]
ok(allcut == [], "P(all three edges cut) = 0, not 1/8")
ok(sum(1 for x in product([0, 1], repeat=3) if x[0] != x[1]) == 4, "each edge marginal 1/2")


ok(expected_cut([0, 1], [(0, 1, 7)]) * 2 == max_cut([0, 1], [(0, 1, 7)]), "single edge: mean is exactly half")
# Weighted step rule: putting vertex k on side 1 rather than 0 changes the conditional expectation
# by (weight to placed neighbours on side 0) - (weight to placed neighbours on side 1).
for G, nv in ((C4, 4),):
    for k in range(nv):
        for pre in product([0, 1], repeat=k):
            p = dict(enumerate(pre))
            w0 = sum(wt for a, b, wt in G if (a == k and b in p and p[b] == 0) or (b == k and a in p and p[a] == 0))
            w1 = sum(wt for a, b, wt in G if (a == k and b in p and p[b] == 1) or (b == k and a in p and p[a] == 1))
            ok(cond_exp(G, {**p, k: 1}) - cond_exp(G, {**p, k: 0}) == w0 - w1, "weighted step rule")
path4 = [(0, 2, 1), (2, 3, 1), (3, 1, 1)]
pp = {}
for k in range(4):
    pp[k] = 0 if cond_exp(path4, {**pp, k: 0}) >= cond_exp(path4, {**pp, k: 1}) else 1
ok([pp[i] for i in range(4)] == [0, 0, 1, 0] and cut_weight(path4, pp) == 2 and max_cut(range(4), path4) == 3,
   "conditional expectations is not optimal on the path 0-2-3-1")


# Week 14: rounding a clause.
def sat_prob(clause, p):
    vs = sorted({v for v, _ in clause})
    tot = F(0)
    for a in product([False, True], repeat=len(vs)):
        asg = dict(zip(vs, a))
        pr = F(1)
        for v in vs:
            pr *= p[v] if asg[v] else 1 - p[v]
        if any(asg[v] == pol for v, pol in clause):
            tot += pr
    return tot


def closed_form(clause, p):
    prod_ = F(1)
    for v, pol in clause:
        prod_ *= (1 - p[v]) if pol else p[v]
    return 1 - prod_


half = {0: F(1, 2), 1: F(1, 2), 2: F(1, 2)}
ok(sat_prob([(0, True), (1, True)], half) == F(3, 4) == closed_form([(0, True), (1, True)], half), "x0 or x1")
ok(sat_prob([(0, True), (0, True)], half) == F(1, 2) and closed_form([(0, True), (0, True)], half) == F(3, 4),
   "x0 or x0: closed form 3/4, probability 1/2")
quarter = {0: F(1, 4), 1: F(1, 4)}
ok(sat_prob([(0, True), (1, True)], quarter) == F(7, 16), "x0 or x1 under Bernoulli(1/4)")
ok(sat_prob([(0, True)], half) == F(1, 2), "fair unit clause: mean 1/2, and 0 on the false draw")
for k in range(3, 40):
    ok(1 - (1 - F(1, k)) ** k >= F(5, 8), f"beta_{k} >= 5/8")
beta = {k: 1 - (1 - F(1, k)) ** k for k in (1, 2, 3)}
alpha = {k: 1 - F(1, 2 ** k) for k in (1, 2, 3)}
ok(beta == {1: 1, 2: F(3, 4), 3: F(19, 27)}, "beta_1..3")
ok(all((alpha[k] + beta[k]) / 2 >= F(3, 4) for k in (1, 2, 3)), "average at least 3/4")
third = {0: F(1, 3), 1: F(1, 3), 2: F(1, 3)}
c3 = [(0, True), (1, True), (2, True)]
ok(sat_prob(c3, third) == F(19, 27) and F(19, 27) < F(3, 4), "LP-only arm below 3/4 on an optimal LP point")
ok(sat_prob(c3, half) == F(7, 8), "Johnson arm 7/8")
ok(1 - sat_prob(c3, third) == F(8, 27), "a single sample satisfies nothing with probability 8/27")

print(f"all {checks} checks passed")
