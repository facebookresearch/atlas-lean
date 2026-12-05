# Unit 5. Quantiles and revenue curves

[Course guide](README.md) · Previous: [Unit 4. Order statistics and competition payments](unit-04-order-statistics-and-competition-payments.md) · Next: [Unit 6. Incentive compatibility, virtual surplus and the optimal auction](unit-06-ic-virtual-surplus-and-the-optimal-auction.md)

## Learning objectives

1. Define the raw revenue curve $P(q) = q\,v(q)$, $v(q) = \sup\{p : \mu([p,\infty)) \ge q\}$, and the single-agent price-lottery curve,
   and say where they coincide.
2. Define regularity by concavity of the raw curve and derive its structural consequences: no
   interior gap in the support, and an atom only at the top.
3. Prove the chord and tangent bounds for concave curves used in Units 8 and 10.
4. Prove that with a positive continuous density on an interval, regularity is equivalent to a
   nondecreasing virtual value, and that monotone hazard rate implies regularity but not conversely.
5. Handle $q \to 0$ correctly: an unbounded law can have $\lim_{q\to0^+}P(q) > 0$.
6. Explain why concavity of a price-lottery polygon is not the regularity hypothesis of the
   sources, with a family on which the anonymous-pricing guarantee fails.

## Prerequisites

- [Unit 3](unit-03-sale-events-atoms-and-coupling.md) (the acceptance probability is $\mu([p,\infty))$).
- `S.FiniteValuePrior` and its `tailQuantile`, `revenueKnot`, `IsRevenueCurve`; `S.virtualValue`.

## Notes

### 5.1 Two curves

For a law $\mu$ on $[0,\infty)$ with lower support end $\ell = \inf \operatorname{supp}\mu$ and
$q \in (0,1]$, let $v(q) = \sup\{p \ge 0 : \mu([p,\infty)) \ge q\}$ (course guide; JQ §2.3). The
map $p \mapsto \mu([p,\infty))$ is nonincreasing and left-continuous, so the supremum is attained:
$\mu([v(q),\infty)) \ge q$, and $v(1) = \ell$. The **raw revenue curve** is $P(q) = q\,v(q)$.

A single agent who must receive the item with ex ante probability exactly $q$ can be served by a
lottery over posted prices. The **price-lottery curve** $\bar P$ is the least concave function on
$[0,1]$ lying above the no-sale point $(0,0)$ and the points $(\mu([p,\infty)),\ p\,\mu([p,\infty)))$, $p \ge 0$;
the no-sale point is included explicitly because an unbounded support has no price above it, and it
makes $\bar P(0) = 0$ in every case (a nonnegative concave function on $(0,1]$ extended by 0 at 0 stays
concave). By Jensen, any
randomization over prices with ex ante sale probability $q$ earns at most $\bar P(q)$; Unit 7, Lemma 7.1,
shows that every single-agent IC and IR mechanism earns at most what such a randomization earns.

**Proposition 5.0.** $P \le \bar P$ on $(0,1]$, with equality on $(0,1]$ if and only if $P$ is concave there.

*Proof.* If $\mu([v(q),\infty)) = q$, the point $(q, P(q))$ is the price point of $v(q)$. Otherwise $v(q) = c$
is an atom with $t = \mu((c,\infty)) \le q < \mu([c,\infty))$, and $(q, cq)$ lies on the segment from
$(t, ct)$ to $(\mu([c,\infty)),\ c\,\mu([c,\infty)))$; the first end is a limit of price points (prices
decreasing to $c$) or $(0,0)$ when $t = 0$, and $\bar P$ is concave and continuous on $(0,1)$, so
$P(q) \le \bar P(q)$. Conversely, every price point satisfies $p\,s \le s\,v(s) = P(s)$ with
$s = \mu([p,\infty))$, because $p$ itself sells with probability $s$; so a concave $P$ (extended by
$\lim_{q\to0^+}P \ge 0$ at 0) is a concave majorant and $\bar P \le P$. If $P = \bar P$ on $(0,1]$, $P$ is concave
because $\bar P$ is. $\square$

So the two curves coincide exactly for regular laws, and differ for every irregular law, continuous or
not: a law with a continuous positive density on an interval whose virtual value decreases somewhere
has a non-concave $P$ (Proposition 5.3) and a concave $\bar P$. At atoms, for example:
for the uniform law on $\{1, 2\}$, $P(q) = 2q$ on $(0, 1/2]$ and $P(q) = q$ on $(1/2, 1]$ (a drop
from $1$ to $1/2$ at $q = 1/2$), while $\bar P$ is the concave interpolation of $(0,0)$, $(1/2, 1)$,
$(1, 1)$.

**Regular** means $P$ is concave on $(0,1]$. This is the class of HR, A, J and JQ; replacing $P$ by
its concave envelope would make every law regular.

### 5.2 Structure of regular laws

**Lemma 5.1.** If $P$ is concave on $(0,1]$ then (a) $\operatorname{supp}\mu$ is an interval, and (b)
$\mu$ has at most one atom, at $\sup\operatorname{supp}\mu$ when that is finite. Consequently, for
every $p \ge \ell$ with $s = \mu([p,\infty)) > 0$ (that is, $p$ below the top of the support, or equal
to it when the top is an atom), one has $v(s) = p$ and $P(s) = p\,s$.

*Proof.* (a) Suppose $(a,b)$ is a maximal open gap with $a, b \in \operatorname{supp}\mu$, and
let $s = \mu([b,\infty))$; then $0 < s < 1$, since $b$ and $a$ are in the support. For $q \le s$,
$\mu([b,\infty)) \ge q$ gives $v(q) \ge b$, so $P(s) \ge s b$. For $q > s$, every $p \in (a, b]$ has
$\mu([p,\infty)) = s < q$, so $v(q) \le a$ and $P(q) \le q a$. Thus $\limsup_{q \downarrow s} P(q) \le s a < s b \le P(s)$:
$P$ is not continuous at the interior point $s$, but a concave function on an interval is
continuous in its interior.

(b) Suppose an atom of mass $m > 0$ at $c$ with $t = \mu((c,\infty)) > 0$. For $q \in (t, t+m]$,
$\mu([c,\infty)) = t + m \ge q$ while $\mu([p,\infty)) \le t < q$ for $p > c$, so $v(q) = c$ and
$P(q) = cq$: slope $c$ on $(t, t+m]$. For $q < t$ some $p > c$ has $\mu([p,\infty)) \ge q$ (these
tails increase to $t$ as $p \downarrow c$), so $v(q) > c$ and $P(q) > cq$. If $v(t) > c$, then
$P(t) > ct = \lim_{q\downarrow t}P(q)$ and $P$ is discontinuous at $t$. If $v(t) = c$, the chord
slopes from $q < t$ to $t$ are $\frac{ct - q\,v(q)}{t - q} < c$, smaller than the slope $c$ to the
right of $t$, which concavity forbids. Either way, a contradiction.

For the last claim: with an interval support and no atom below the top, $\mu([x,\infty)) < s$ for
every $x > p$ (the interval $[p, x)$ carries positive mass, or $x$ exceeds the top), while
$\mu([p,\infty)) = s$; hence $v(s) = p$. $\square$

So a discrete regular law is a point mass. Lemma 5.1 gives only necessary conditions; that the
triangular laws of A and J (continuous part plus an atom at the top) are regular is Boundary
example 4.

### 5.3 Chord and tangent bounds

**Lemma 5.2.** Let $P$ be concave on $[q_0, 1]$ with $P(1) \ge 0$. For $s \in [q_0, 1]$,
$P(s) \ge P(q_0)\,\dfrac{1-s}{1-q_0}$ (when $q_0 < 1$). If $P$ is concave on $(0,1]$ and
differentiable at $q_0$, then $P(s) \le P(q_0) + P'(q_0)(s - q_0)$.

*Proof.* Concavity on the segment from $q_0$ to $1$: $P(s) \ge \tfrac{1-s}{1-q_0}P(q_0) + \tfrac{s-q_0}{1-q_0}P(1)$,
and the last term is nonnegative. The tangent bound is the supporting-line property. $\square$

### 5.4 Smooth case, virtual values, MHR

**Proposition 5.3.** Let $\mu$ have a continuous density $g > 0$ on $[a, b]$ (or $[a, \infty)$).
On the interior, $P'(q) = \varphi(v(q))$ with $\varphi(v) = v - \dfrac{1 - G(v)}{g(v)}$, and $P$ is
concave iff $\varphi$ is nondecreasing.

*Proof.* $v(q)$ solves $1 - G(v) = q$, so $v'(q) = -1/g(v(q))$. Then
$P'(q) = v(q) + q v'(q) = v - (1-G(v))/g(v) = \varphi(v(q))$. Since $v$ is strictly decreasing in
$q$, $P'$ is nonincreasing in $q$ iff $\varphi$ is nondecreasing in $v$. $\square$

Hazard rate $h = g/(1-G)$ where $1 - G > 0$. Then $\varphi = v - 1/h$, so nondecreasing $h$
(MHR) makes $\varphi$ strictly increasing: MHR implies regular. The converse fails: the
equal-revenue law $G(v) = 1 - 1/v$ on $[1, \infty)$ has $\varphi \equiv 0$ (regular) and
$h(v) = 1/v$ decreasing (not MHR). So does its cap at $H$.

### 5.5 The endpoint $q = 0$

For the equal-revenue law $P(q) = 1$ on $(0,1]$; for $\mathrm{TRI}(\infty)$, with CDF $x/(x+1)$,
$P(q) = 1 - q$. Both have $\lim_{q\to0^+}P(q) = 1$, but their prices behave differently. Under
the equal-revenue law every finite price $p \ge 1$ earns exactly $p \cdot (1/p) = 1$. Under
$\mathrm{TRI}(\infty)$ a finite price $p \ge 0$ earns $p/(p+1) < 1$, which tends to 1 as
$p \to \infty$ but never reaches it. Setting "$P(0) = 0$" for these laws would make $P$
discontinuous at 0 and, in Unit 6, would hide revenue the virtual-value formula does not see.

### 5.6 Warning: which curve defines "regular" for atoms

The guarantees of Units 8 to 12 are theorems about the class the sources define. JQ (§§2.1–2.3)
takes the CDF left-continuous, $F_i(p) = \Pr(v_i < p)$, so that $p(1 - \prod_i F_i(p))$ is exactly
the ties-buy receipt; defines regularity by a nondecreasing virtual value (with $-\infty$ on a gap)
or, equivalently, by a revenue-quantile curve that is continuous and concave on $[0,1]$; sets
$r_i(0) = \lim_{p\to\infty} p(1 - F_i(p))$, which is 1 for the equal-revenue law; and records the
consequences of Lemma 5.1 (one closed interval of support, at most one atom, at the top). J and A
use the same raw curve. Under these definitions the only regular discrete laws are point masses.

Calling a discrete law "regular" because a *price-lottery polygon* through its knots is concave
defines a different, larger class, and the constant-factor guarantees fail on it:

> **Example.** For $i = 1,\dots,n$ let $v_i \in \{0, H_i\}$ independently with $H_i = 2^{i+2}$ and
> $\Pr(v_i = H_i) = 1/H_i$. Each law's polygon through $(0,0)$, $(1/H_i, 1)$, $(1, 0)$ is a
> triangle, hence concave; its raw curve is $H_i q$ on $(0, 1/H_i]$ and $0$ on $(1/H_i, 1]$, not
> concave. Every anonymous price earns at most 2: at $p \in (H_{k-1}, H_k]$ only bidders
> $i \ge k$ can buy, so $\mathrm{AP}(p) \le p\sum_{i\ge k} H_i^{-1} \le 2p/H_k \le 2$. Posting $H_i$ to
> bidder $i$ in decreasing order of $H_i$ earns
> $\sum_i \prod_{j \text{ before } i}(1 - H_j^{-1}) \ge n(1 - \sum_j H_j^{-1}) \ge 3n/4$.
> So $\mathrm{OPT}/\mathrm{AP} \ge \mathrm{SPM}/\mathrm{AP} \ge 3n/8$, unbounded in $n$
> (for $n = 20$: $\mathrm{AP} \approx 1.9989$, $\mathrm{SPM} \approx 19.757$).

This is not a counterexample to any published theorem: these laws are irregular in the sources'
sense. It shows that a statement for atomic or finite priors has to say which curve it calls
concave, and that "all discrete regular laws" without that choice is not a hypothesis under which
one constant holds for every atom model. The finite-prior revenue curve in ATLAS
(`S.FiniteValuePrior.IsRevenueCurve`) is the polygon, so a theorem from Units 8 to 12 stated over
`FiniteValuePrior` needs the raw-curve condition, or the point-mass restriction, as an explicit
hypothesis.

## Boundary examples

1. Uniform $[0,b]$: $P(q) = bq(1-q)$, concave.
2. Uniform on $\{1,2\}$: irregular (raw curve drops), but its price-lottery curve is concave.
3. Equal revenue: regular, not MHR, $P(0^+) = 1$.
4. $\mathrm{TRI}(v,q)$ for finite $v$: $P$ is linear with slope $v$ on $(0, q]$ and linear from
   $(q, vq)$ to $(1, 0)$; concave. $\mathrm{TRI}(v,1) = \delta_v$.

## Problems

**5.1 (short).** Compute $P$ for the uniform law on $[0,b]$ and check concavity.

**5.2 (short).** Show the equal-revenue law is regular and not MHR, and compute $P$.

**5.3 (proof).** Prove Lemma 5.1.

**5.4 (proof).** Prove Proposition 5.3 and the implication MHR $\Rightarrow$ regular.

**5.5 (higher level).** For the uniform law on $\{1,2\}$ compute $P$ and $\bar P$, show that the
revenue-maximizing single-agent mechanism at ex ante probability $q = 3/4$ earns $\bar P(3/4)$, and
describe it as a lottery over prices.

## Worked solutions

**5.1.** $G(x) = x/b$ on $[0,b]$; $v(q) = b(1-q)$; $P(q) = bq(1-q)$; $P'' = -2b < 0$.

**5.2.** $1 - G(v) = 1/v$, so $v(q) = 1/q$ and $P(q) = 1$ on $(0,1]$: constant, concave. $\varphi(v) = v - (1/v)/(1/v^2) = 0$,
nondecreasing. $h(v) = (1/v^2)/(1/v) = 1/v$, strictly decreasing: not MHR.

**5.3, 5.4.** In §5.2 and §5.4.

**5.5.** Knots: price 2 sells with probability $1/2$ (revenue 1); price 1 sells with probability 1
(revenue 1). $\bar P$ is $2q$ on $[0,1/2]$ and $1$ on $[1/2,1]$. At $q = 3/4$: post 2 with
probability $1/2$ and 1 with probability $1/2$; sale probability $\tfrac12\cdot\tfrac12 + \tfrac12\cdot1 = \tfrac34$,
revenue $\tfrac12\cdot1 + \tfrac12\cdot1 = 1 = \bar P(3/4)$, while $P(3/4) = 3/4$. No IC mechanism does
better by the Jensen bound of §5.1.

## Lean cross-references (ATLAS at `94ece870`)

- `S.FiniteValuePrior` (module `.../IronedVirtualValuation.lean`): finitely many values in
  strictly increasing order with positive masses. `S.FiniteValuePrior.tailQuantile j` is the
  probability of being *at or above* the $j$-th value (the ties-buy acceptance probability);
  `S.FiniteValuePrior.revenueKnot` is value times tail quantile; `S.FiniteValuePrior.IsRevenueCurve R`
  says $R$ is affine between adjacent knots and passes through them, ending at $(0,0)$. That is
  the price-lottery interpolation of §5.1, not the raw curve $P$; under it the uniform law on
  $\{1,2\}$ has a concave curve. The raw curve passes through every knot
$(\mu([v_j,\infty)),\ v_j\,\mu([v_j,\infty)))$, and on $(0, \text{mass of the top value}]$ it agrees with
the polygon as well. A result of Units 8 to 12 stated over `FiniteValuePrior` carries
  the raw-curve condition of this unit (or the point-mass restriction) as an explicit hypothesis.
- `S.IsLeastConcaveMajorant`, `S.IsLeastConcaveMajorant.self`,
  `S.FiniteValuePrior.AreIronedVirtualValues`: the concave majorant and its slopes for finite priors.
- `S.virtualValue f a b hf1` (module `.../VirtualValuation.lean`): $\varphi$ for a density $f$
  normalized on $[a,b]$.
- `S.virtualValue_mul_density` gives $\varphi f = t f - (1 - F)$, the identity behind Proposition 5.3.

### Companion proofs

The following links identify exact source revisions. Each item gives the status of its pull
request on 2026-12-05 ([link status](README.md#companion-link-status)); an open pull request is linked at a specific revision, not as evidence that its results have
landed. Read each theorem with its stated hypotheses.

- [ThresholdChordPricing](https://github.com/facebookresearch/atlas-lean/blob/87f164e6b4b98e92c137081b03a1dfaa76392d4b/MathlibExt/GameTheory/MechanismDesign/ThresholdChordPricing.lean) ([PR #19122](https://github.com/facebookresearch/atlas-lean/pull/19122), open on 2026-12-05; linked at the checked revision): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.quantilePrice`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.revenueCurve`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.IsRegular`. This covers raw concavity on (0,1]; zero allocation is not the limiting price revenue at infinity.
- [MonotoneHazardRegularity](https://github.com/facebookresearch/atlas-lean/blob/dba722428ed5e446c35b5882e245a6f97d03cb72/MathlibExt/GameTheory/MechanismDesign/MonotoneHazardRegularity.lean) ([PR #19198](https://github.com/facebookresearch/atlas-lean/pull/19198), merged into `main` on 2026-12-04 as commit `ec774c5f`; the link is the course snapshot of `main`): `MathlibExt.GameTheory.MechanismDesign.SingleParameter.strictMonoOn_virtualValue_of_monotoneOn_hazard`. This covers positive density and survival; the accompanying truncated-law example separates the converse.
- [DiscreteBernoulliPricing](https://github.com/facebookresearch/atlas-lean/blob/63df20ce585e41b65a1b020503a3501153c8808b/MathlibExt/GameTheory/MechanismDesign/DiscreteBernoulliPricing.lean) ([PR #19270](https://github.com/facebookresearch/atlas-lean/pull/19270), open on 2026-12-05; the link is the revision checked
  for this course, and the pull request has later commits): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.geometricBernoulli_polygonal_boundary`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.exists_geometricBernoulli_sequentialBenchmark_gt_mul_anonymous`. This covers a family with concave price-lottery polygons but unbounded loss from a common offer.
