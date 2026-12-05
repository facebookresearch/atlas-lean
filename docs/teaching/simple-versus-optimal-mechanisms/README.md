# Simple vs. Optimal Mechanisms: course guide

This guide fixes the conventions, notation and sources that all fifteen units use. Each unit file
(`unit-01-...` to `unit-15-...`) is self-contained lesson material: learning objectives, named
prerequisites, notes with proofs, boundary examples, graduated problems and worked solutions,
source locators and cross-references to Lean declarations in ATLAS.

Units 1 to 14 are the core. Unit 15 is a dated research frontier and is kept separate from the
core on purpose: its main question is open in the literature cited there.

## Standing model

- One indivisible item, a seller with value 0, and finitely many bidders $i \in N = \{1,\dots,n\}$,
  $n \ge 1$ unless a unit says otherwise ($n = 0$ appears only as a boundary case).
- Bidder $i$ has a private value $v_i \ge 0$ drawn from a known Borel probability law $\mu_i$ on
  $[0,\infty)$; values are mutually independent, so the profile law is the product
  $\mu = \mu_1 \otimes \dots \otimes \mu_n$. Identical laws (i.i.d.) are a special case, never an
  assumption, unless a statement says so.
- Utilities are quasilinear and risk neutral: a bidder who receives the item with probability $x$
  and pays $t$ gets $v x - t$.
- Revenue is the expected sum of payments under truthful reports, $\mathbb{E}_\mu[\sum_i t_i(v)]$.
- **Ties buy.** A bidder whose value equals the offered price or reserve accepts. The probability
  that bidder $i$ accepts price $p$ is therefore $\mu_i([p,\infty)) = 1 - G_i(p^-)$, where $G_i$ is
  the right-continuous CDF $G_i(p) = \mu_i((-\infty,p])$ and $G_i(p^-)$ its left limit. JQ
  (§2.1) takes CDFs left-continuous, $F_i(p) = \Pr(v_i < p)$, so its $1 - F_i(p)$ is exactly this
  probability. J writes the triangular CDF right-continuously ($F_i(v_i) = 1$), so its formula
  $p(1 - \prod_i F_i(p))$ agrees with the ties-buy receipt except at an atom, where the supremum
  over $p$ is unaffected but the value at the atom is not. Unit 3 works the difference.
- **Quantiles.** For a law $\mu$ on $[0,\infty)$ and $q \in (0,1]$, the value at quantile $q$ is the
  largest price that sells with probability at least $q$ under the ties-buy rule,
  $$v(q) = \sup\{p \ge 0 : \mu([p,\infty)) \ge q\},$$
  the convention of JQ §2.3 ($r_i(q) = q\max\{p : F_i(p) \le 1-q\}$ with left-continuous $F_i$).
  The supremum is attained, so $\mu([v(q),\infty)) \ge q$, and $v(1)$ is the lower end of the
  support. The raw revenue curve is $P(q) = q\,v(q)$ on $(0,1]$. A lower inverse
  $\inf\{x : G(x) \ge 1-q\}$ agrees with $v(q)$ except at the countably many $q$ where the support
  has a gap, and is $-\infty$ at $q = 1$; for regular laws (Unit 5, Lemma 5.1) they agree on
  $(0,1)$. At $q = 0$ two different objects appear and are kept apart: JQ's curve value
  $r_i(0) = \lim_{p\to\infty} p\,\mu([p,\infty))$, which is 1 for the equal-revenue law, and, in
  the ex ante relaxation, the zero allocation, which earns 0 (Unit 7).
- **Regular** means the raw revenue curve $P$ is concave on $(0,1]$. With a positive continuous
  density on an interval this is equivalent to a nondecreasing virtual value
  $\varphi(v) = v - (1-G(v))/g(v)$ (Unit 5). Regularity is never obtained by replacing $P$ with its
  concave envelope (every law has one), nor by concavity of a price-lottery polygon through a
  discrete law's knots: on that larger class anonymous pricing has no constant guarantee
  (Unit 5, §5.6).
- **Ratios.** A worst-case ratio is a supremum over finite $n$ and over the stated distribution
  class of $A(\mu)/B(\mu)$ with $0 < B(\mu) < \infty$; inequalities are proved by cross
  multiplication. Instances with $B = 0$ or $A = \infty$ are excluded by hypothesis and examined
  separately. A sequence of finite instances approaches a supremum; no bidder has infinite value.

## Mechanism classes

| Symbol | Mechanism | Notes |
|---|---|---|
| OPT | supremum of expected revenue over Bayesian incentive compatible, interim individually rational mechanisms with integrable payments and ex post feasible lotteries | Unit 1 and Unit 6; DSIC with ex post IR is a subfamily |
| AP | anonymous pricing: one price $p$ for everyone, the first bidder in any fixed order who accepts buys at $p$ | revenue does not depend on the order |
| AR | second-price auction with an anonymous reserve $r$: no eligible bidder (value $\ge r$), no sale; one, sells at $r$; two or more, the highest eligible wins at the second-highest value | ties broken by any fixed rule |
| SPM | sequential posted pricing: an order $\sigma$ and personal prices $p_i$; the first bidder in order whose value is at least his price buys at that price | |
| EAR | ex ante relaxation $\sup\{\sum_i P_i(q_i) : q_i \in [0,1], \sum_i q_i \le 1\}$ with the right revenue curves | an upper bound, not a mechanism (Unit 7) |

$\mathrm{AP}(\mu) = \sup_{p \ge 0} \mathrm{AP}(p,\mu)$, and so on for the others. The course writes
$\sup$ throughout and proves attainment separately where it is used.

## Sources and how they are cited

Problems and solutions in these notes are original; the sources below are cited for the results
and definitions they state, not as authors of the exercises.

| Key | Source | Locators used |
|---|---|---|
| HR | J. D. Hartline and T. Roughgarden, *Simple versus optimal mechanisms*, Proc. 10th ACM EC (2009), pp. 225–234 | §2; Theorem 3.7 (matroid environments, regular values, VCG with monopoly reserves is a 2-approximation); Example 3.11; Theorem 4.4; §5: Theorem 5.1 (single item, regular, anonymous reserve is a 4-approximation), Example 5.2 (lower bound 2), Proposition 5.3; §6 (the "closer to 4 or to 2" question) |
| M | R. B. Myerson, *Optimal auction design*, Mathematics of Operations Research 6(1) (1981), pp. 58–73 | §§2–4, eqs. (3.5), (4.1), (4.6), (4.10), (4.12); §§5–6, eq. (5.1) |
| R | T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford, Fall 2013, Lecture 5 and Lecture 6 | L6 eq. (1) (expected revenue equals expected virtual welfare for DSIC auctions); L6 Theorem 2.1 (prophet inequality); L6 §3; L6 Theorem 4.1 (Bulow–Klemperer) |
| A | S. Alaei, J. D. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, *Optimal auctions vs. anonymous pricing*, Games and Economic Behavior 118 (2019), pp. 494–510 | §§2–7; Theorem 3.1; §7 (simulations). The author version arXiv:1507.02615 states the main theorem as Theorem 1.1, with the formula for $\rho$ used in Unit 10; its section and lemma numbering differ from the journal's |
| J | Y. Jin, P. Lu, Z. G. Tang and T. Xiao, *Tight revenue gaps among simple mechanisms*, SIAM Journal on Computing, doi:10.1137/19M126178X | Theorems 1–3, Lemmas 1, 2, 7, 9, Examples 1–4, Remarks 1, 3, 4, Tables 1–3. Page numbers refer to the author version arXiv:1804.00480v2 (22 Jan 2020); see the table below |
| JQ | Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight approximation ratio of anonymous pricing*, Proc. 51st ACM STOC (2019), pp. 674–685, doi:10.1145/3313276.3316331; arXiv:1811.00763 | Theorem 1 (single item, independent regular values: $\sup \mathrm{OPT}/\mathrm{AP} = C^*$) |

J and JQ are different papers. J's Theorem 1 is about SPM versus AP; JQ's Theorem 1 is about OPT
versus AP. The two theorems share the constant $C^*$ and must not be cited for each other.

Locators in J (arXiv v2 pagination):

| Item | Page | Content |
|---|---|---|
| §1.1–1.2 | 3–4 | results; OPT vs AP conjecture confirmed by JQ |
| §2.1 | 5 | regularity by concave revenue curve; triangular law $\mathrm{TRI}(v,q)$; limit law $\mathrm{TRI}(\infty)$ with CDF $p/(p+1)$ |
| §2.2, Lemma 1 | 6–7 | mechanism definitions; for triangular instances OPT = SPM $= \sum_i v_i q_i \prod_{j<i}(1-q_j)$ |
| Theorem 1 | 7 | $\sup \mathrm{SPM}/\mathrm{AP} = C^* = 2 + \int_1^\infty (1 - e^{-Q(x)})\,dx \approx 2.6202$, $Q(p) = -\ln(1-p^{-2}) - \tfrac12 \sum_{k\ge1} k^{-2} p^{-2k}$ |
| Lemma 2 | 8 | reduction of a regular instance to a triangular one (SPM up, AP pointwise down) |
| Example 1, Lemmas 5–6 | 11–12 | lower-bound family for Theorem 1 |
| Lemma 7 | 13 | $\mathrm{AR}(p) = p(1 - D_1(p)) + \int_p^\infty (1 - D_2(x))\,dx$ |
| Theorem 2 | 14 | $\sup \mathrm{AR}/\mathrm{AP} = \pi^2/6$ in the asymmetric general, asymmetric regular and i.i.d. general settings |
| Example 2, Remark 2 | 14–15 | i.i.d. irregular family $F_n = (1-p^{-1})^{1/n}$; small-$n$ table |
| Example 3, Lemma 8 | 15–16 | asymmetric regular family for Theorem 2 |
| Example 4, Lemma 9, Remark 3 | 16–17 | the HR two-bidder instance; AR on triangular instances is maximized at a monopoly price |
| Theorem 3 | 17 | three-bidder instance with ratio 2.1361 and four-bidder instance with ratio 2.1596 for OPT vs AR |
| Remark 4 | 18 | conjecture that the worst case of OPT vs AR is a triangular instance |
| §6, Tables 1–3 | 18–19 | summary; asymmetric regular OPT vs AR listed as $[2.1596, C^*]$ |

## Lean cross-references

Baseline cross-references use ATLAS `main` at `94ece870a2df1888045955a872d11be5df4d69f3`.
Each unit’s **Companion proofs** section links additional declarations at exact revisions: a
dated snapshot of `main` for merged pull requests, the checked pull-request commit otherwise; see
[Companion link status](#companion-link-status). Abbreviations:
`MD` = `MathlibExt.GameTheory.MechanismDesign`, `S` = `MD.SingleParameter`. A cross-reference says
how the declaration's hypotheses compare with the unit's statement; a mismatch (compact support,
continuous density, a strict acceptance rule) is part of the reference.

Mathlib names (`MeasureTheory.Measure.pi_pi`, `ProbabilityTheory.cdf_eq_real`) refer to the
Mathlib revision pinned by that commit.

### Companion link status

Checked on 2026-12-05 against the course snapshot of `main`, commit
[`dba72242`](https://github.com/facebookresearch/atlas-lean/commit/dba722428ed5e446c35b5882e245a6f97d03cb72)
(2026-12-05, 03:58 UTC). Of the 28 linked pull requests, 12 had merged into `main`: #19089, #19091, #19092, #19110, #19117, #19176, #19188, #19192, #19196, #19198,
#19203 and #19225. Their items link the file at the snapshot commit and name the merge commit; a
client that imports each of their modules and `#check`s every name the items list compiles at the
snapshot. #19091 merged its mechanism as the module `PersonalizedSequentialPostedPrice`, which
Unit 2 links. The other 16 were open, 11 of them stacked on other pull-request branches rather than
on `main`. An open pull request is not evidence that its results have landed. Each open item links the exact revision checked
for this course; an item says when its pull request has later commits. Merging this guide does not
put the declarations of an open pull request on `main`. The Unit 14 exercise uses only declarations
on `main`.

To refresh an item, read the pull request's state and latest commit. If it merged, link the same
path at a dated snapshot commit of `main`, compile a client that imports the module and `#check`s
every name the item lists, and mark the item merged with the date and merge commit. If it is still
open, keep the link, or move it to the latest commit after the same compile check, and update the
date. If it closed without merging, remove the item and every statement that relies on it.

## Unit map

| Unit | Topic | Builds on |
|---|---|---|
| 1 | [Bayesian environment and incentives](unit-01-bayesian-environment-and-incentives.md) | none |
| 2 | [Benchmarks as mechanisms](unit-02-benchmarks-as-mechanisms.md) | 1 |
| 3 | [Sale events, atoms and coupling](unit-03-sale-events-atoms-and-coupling.md) | 2 |
| 4 | [Order statistics and competition payments](unit-04-order-statistics-and-competition-payments.md) | 2, 3 |
| 5 | [Quantiles and revenue curves](unit-05-quantiles-and-revenue-curves.md) | 3 |
| 6 | [Incentive compatibility, virtual surplus and the optimal auction](unit-06-ic-virtual-surplus-and-the-optimal-auction.md) | 1, 5 |
| 7 | [Ex ante relaxation](unit-07-ex-ante-relaxation.md) | 5, 6 |
| 8 | [A constructive constant-factor bound for anonymous pricing](unit-08-constructive-ap-bound.md) | 3, 5, 7 |
| 9 | [Hartline–Roughgarden: anonymous reserves and monopoly reserves](unit-09-hartline-roughgarden.md) | 2, 4, 6, 7, 8 |
| 10 | [The sharp ex ante bound](unit-10-sharp-ex-ante-bound.md) | 7, 8 |
| 11 | [Tight gaps among simple mechanisms](unit-11-tight-simple-mechanism-gaps.md) | 4, 5, 10 |
| 12 | [The tight optimal-auction gap for anonymous pricing](unit-12-tight-optimal-auction-gap.md) | 6, 11 |
| 13 | [Known priors versus competition](unit-13-known-priors-vs-competition.md) | 4, 6 |
| 14 | [Uniform capstone](unit-14-uniform-capstone.md) | 3, 4, 6 |
| 15 | [Frontier: is the worst case for OPT vs AR triangular?](unit-15-frontier-triangular-extremality.md) | 9, 11, 12 |
