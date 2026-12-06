# Unit 15. Frontier: is the worst case for OPT vs AR triangular?

[Course guide](README.md) · Previous: [Unit 14. Uniform capstone](unit-14-uniform-capstone.md)

This unit is separate from the core. It states a question that the sources cited below pose and
leave open, records what is proved around it, and gives exercises on the proved parts. The status
statements are dated: they reflect the literature checked on 2026-12-04, and a search that finds
no resolution is not evidence that none exists.

## Learning objectives

1. State the research question precisely, including which instances count as "triangular".
2. Prove the inclusion direction and the i.i.d. special case.
3. Collect the best known bounds, $2.1596 \lesssim \sup\mathrm{OPT}/\mathrm{AR} \le C^*$, with the source
   of each and the kind of evidence (proof, numerical certificate).
4. Distinguish disproving the factor 2 from identifying the ratio.

## Prerequisites

- [Unit 9](unit-09-hartline-roughgarden.md) (the factor-2 family), [Unit 11](unit-11-tight-simple-mechanism-gaps.md) (Theorem 11.3, truncation of $\mathrm{TRI}(\infty)$),
  [Unit 12](unit-12-tight-optimal-auction-gap.md) (Theorem 12.1).

## The question

Let $\mathcal{R}$ be the set of finite independent instances of regular laws with
$0 < \mathrm{AR} < \infty$ and $\mathrm{OPT} < \infty$, and $\mathcal{T} \subseteq \mathcal{R}$ the instances
in which every law is $\mathrm{TRI}(v,q)$ with $0 < v < \infty$, $0 < q \le 1$.

> **Question.** Is $\displaystyle\sup_{\mathcal{T}} \frac{\mathrm{OPT}}{\mathrm{AR}} = \sup_{\mathcal{R}} \frac{\mathrm{OPT}}{\mathrm{AR}}$?

Sources that pose it or its parts:

- J, Remark 4 (arXiv v2, p. 18): "for any triangular instance: (a) Lemma 1 suggests that Sequential
  Posted-Pricing gives exactly the same revenue as Myerson Auction; that is, (b) the price
  discrimination plays a dominant role in revenue maximization, whereas the buyer competition is
  negligible; (c) given this, we conjecture that the worst case of the Myerson Auction vs. Anonymous
  Reserve problem is reached by a triangular instance."
- J, §1.1 (p. 3): the authors "conjecture that the tight ratio is reached by an instance with infinite
  number of buyers"; Table 2 (p. 19) lists asymmetric regular OPT vs AR as $[2.1596, C^*]$.
- HR, §5, introducing Example 5.2: "a lower bound of two that we suspect is tight"; HR, §6: "is the
  correct answer closer to 4 (Theorem 5.1) or 2 (Example 5.2)?"
- J, abstract and §1.1: J describe the lower bound 2 as conjectured tight by Hartline and Roughgarden
  (2009) and by Alaei et al., and present Theorem 3 as disproving that conjecture. A (arXiv version,
  §1) describe resolving the factor within $[2, 4]$ as open.

Two readings of "reached by a triangular instance" need separating. J's own instances include
$\mathrm{TRI}(\infty)$, a limit of $\mathrm{TRI}(N, 1/N)$ that is regular but not of the form
$\mathrm{TRI}(v,q)$ with finite $v$; and a supremum over $\mathcal{T}$ may be approached by a sequence of
instances with growing $n$ rather than attained. The question above asks only for equality of
suprema, the weakest reading.

## What is proved

**Proposition 15.1 (inclusion).** $\sup_{\mathcal{T}} \le \sup_{\mathcal{R}}$.

*Proof.* Each $\mathrm{TRI}(v,q)$ is regular: its revenue curve is linear with slope $v$ on $(0,q]$ and
linear from $(q, vq)$ to $(1, 0)$, a concave triangle (Unit 5). So $\mathcal{T} \subseteq \mathcal{R}$. $\square$

**Proposition 15.2 (i.i.d. special classes).** $\mathrm{OPT} = \mathrm{AR}$ on i.i.d. instances of
(a) a regular law with a continuous positive density on a compact interval, and (b) a triangular
law $\mathrm{TRI}(v,q)$.

*Proof.* (a) Theorem 6.2 with a common nondecreasing $\varphi$: the optimal rule serves the highest
value when it is at least $r = \inf\{v : \varphi(v) \ge 0\}$, which is the second-price auction with
anonymous reserve $r$. (b) By J's Lemma 1 with all $v_i = v$ (proved in J, Appendix B; not proved in this course; the course's
Theorem 6.2 does not apply because $\mathrm{TRI}(v,q)$ has an atom), $\mathrm{OPT} = \mathrm{SPM} = \sum_{i=1}^n vq(1-q)^{i-1} = v(1 - (1-q)^n)$;
reserve $v$ sells exactly when some value equals $v$, at price $v$, so $\mathrm{AR}(v) = v(1 - (1-q)^n)$
and $\mathrm{AR} \le \mathrm{OPT}$ gives equality. Unbounded i.i.d. regular laws (equal revenue) need the
boundary term of Unit 6, §6.4, and are not covered here. $\square$

**Upper bound.** $\mathrm{AR} \ge \mathrm{AP}$ (Proposition 2.4) and JQ's Theorem 1 give
$\sup_{\mathcal{R}} \mathrm{OPT}/\mathrm{AR} \le C^* \approx 2.6202$. On $\mathcal{T}$, J's Lemma 1 (not proved in this
course) gives $\mathrm{OPT} = \mathrm{SPM}$, so $\sup_{\mathcal{T}}\mathrm{OPT}/\mathrm{AR} \le \sup\mathrm{SPM}/\mathrm{AP} = C^*$
by J's Theorem 1 alone.

**Lower bounds inside $\mathcal{T}$.**

- *Factor 2.* $\mathrm{TRI}(N, 1/N)$ and the point mass $\mathrm{TRI}(1,1)$: $\mathrm{AR} = 1$ exactly and
  $\mathrm{OPT} \ge \mathrm{SPM} = 2 - 1/N$ (Problem 15.2). Ratio $\to 2$.
- *Above 2.* J's Theorem 3 instances with $\mathrm{TRI}(\infty)$ replaced by $\mathrm{TRI}(N,1/N)$:
  at $N = 10^6$ the three-bidder instance has $\mathrm{SPM} = 2.136076$ and maximal AR $1.0000002$
  (evaluated at the monopoly prices, which suffice by J's Lemma 9, and on a grid), ratio $2.13608$.
  The four-bidder instance gives about $2.1596$. These are numerical certificates of a ratio above
  2 with a margin of 0.13; they are not exact values.

So the lower bound 2 that HR suspected tight is not the answer (J, Theorem 3), already inside the
closure of $\mathcal{T}$ in the sense of Problem 15.5, and the value of $\sup\mathrm{OPT}/\mathrm{AR}$ over either
class is not identified.

## Later literature checked

| Source | What it says about OPT vs AR, asymmetric regular |
|---|---|
| JQ, arXiv:1811.00763, §1 | improves the upper bound to $C^*$; "Whether our upper bound of $C^* \approx 2.62$ is tight or not remains unknown"; best lower bound 2.15 |
| Jin, Lu, Qi, Tang, Xiao, ACM SIGecom Exchanges 17(2), Oct. 2019, §4 | "the final answer sits in the range of [2.15, 2.62]"; neither bound believed tight; conjecture that the worst case has infinitely many buyers |
| Feng and Jin, *Beyond Regularity: Simple versus Optimal Mechanisms, Revisited*, arXiv:2411.03583v1 (Nov. 2024), §1.1 | lists the worst-case ratio $\inf \mathrm{AR}/\mathrm{OPT}$ of the uniform reserve to Myerson's auction for asymmetric regular buyers as $[0.3817, 0.4630]$, the four-digit roundings of $1/C^* \approx 0.381656$ and $1/2.1596 \approx 0.46305$, and calls the tight bound open; in the direction of this unit this is $2.1596 \lesssim \sup \mathrm{OPT}/\mathrm{AR} \le C^*$, not the reciprocals of the rounded endpoints (a preprint: it reports status, it settles nothing) |

No source found states a resolution of the question, an improvement of either bound, or a proof or
disproof that triangular instances are extremal.

If the question is settled later, Propositions 15.1 and 15.2 and the bounds above remain correct
statements.

## Problems

**15.1 (short).** Show $\mathrm{TRI}(v,q)$ is regular and compute its virtual value on $[0, v)$ and at the atom.

**15.2 (short).** For $\mathrm{TRI}(N,1/N)$ together with a point mass at 1, show $\mathrm{AR} = 1$ and
$\mathrm{SPM} = 2 - 1/N$.

**15.3 (proof).** Prove Propositions 15.1 and 15.2.

**15.4 (proof).** For a finite triangular instance, prove $\mathrm{OPT}/\mathrm{AR} \le \mathrm{SPM}/\mathrm{AP}$ and
deduce $\sup_{\mathcal{T}}\mathrm{OPT}/\mathrm{AR} \le C^*$ from J's Theorem 1, without JQ.

**15.5 (higher level).** Let $I$ be an instance containing $\mathrm{TRI}(\infty)$ and finitely many triangular
laws with finite tops at most $V$, and $I_N$ the instance with $\mathrm{TRI}(N,1/N)$ in its place. Show
$\mathrm{SPM}(I_N) \to 1 + \mathrm{SPM}(\text{rest})$ and $\sup_r \mathrm{AR}(r; I_N) \to \max\{\sup_{r \le V}\mathrm{AR}(r; I), 1\}$.

## Worked solutions

**15.1.** Revenue curve: Proposition 15.1. On $[0,v)$, $1 - F(x) = \tfrac{vq}{(1-q)x + vq}$ and
$f(x) = \tfrac{(1-q)vq}{((1-q)x+vq)^2}$, so $\varphi(x) = x - \tfrac{(1-q)x + vq}{1-q} = -\tfrac{vq}{1-q} < 0$
for $q < 1$: constant and negative. At the atom the virtual value is $v$ (J, footnote 7). Nondecreasing.

**15.2.** $\Pr(X \ge t) = 1/((1 - 1/N)t + 1)$ for $0 < t \le N$, and the point mass is 1. For
$r \le 1$ the point mass is eligible, so $\mathrm{AR}(r) = r + \int_r^1 \Pr(X > t)\,dt$ (the
second-highest value exceeds $t < 1$ iff $X > t$), which is $< r + (1 - r) = 1$ for $r < 1$ and $= 1$
at $r = 1$. For $1 < r \le N$ only $X$ can buy: $\mathrm{AR}(r) = r/((1-1/N)r + 1) \le 1$, with equality
at $r = N$. For $r > N$ it is 0. So $\mathrm{AR} = 1$. SPM: offer $N$ to $X$ (accepted with probability
$1/N$), then 1 to the point mass: $1 + (1 - 1/N)$.

**15.3.** Above.

**15.4.** J's Lemma 1 (cited, not proved here): $\mathrm{OPT} = \mathrm{SPM}$ on finite triangular instances;
Proposition 2.4: $\mathrm{AR} \ge \mathrm{AP}$. Divide.

**15.5.** The SPM posting $N$ first earns $N\cdot\tfrac1N = 1$ from it and continues with probability
$1 - 1/N$. For AR: the CDF of $\mathrm{TRI}(N,1/N)$ converges to $x/(x+1)$ pointwise and is
within $O(1/N)$ uniformly on $[0,V]$; on $r \le V$ both terms of Proposition 4.1 converge uniformly
(the integrand is bounded by 1 on an interval of length at most $V$). For $r > V$ only the large bidder can
buy and $\mathrm{AR}(r; I_N) = r/((1-1/N)r + 1) \le 1$, with sup 1 at $r = N$. Numerically, for J's
three-bidder instance, $\sup_r\mathrm{AR}(r; I_N) = 1.00022$ at $N = 10^3$ and $1.0000002$ at $N = 10^6$.

## Lean cross-references (ATLAS at `94ece870`)

- Proposition 15.2 rests on the optimal-auction node of Unit 6 and, for the reserve, on
  `MD.monotone_allocation_of_monotone_virtualValue`; the other results of this unit use only the
  objects of Units 2, 4 and 5.

### Companion proofs

The following links identify exact source revisions. Each item gives the status of its pull
request on 2026-12-05 ([link status](README.md#companion-link-status)); an open pull request is linked at a specific revision, not as evidence that its results have
landed. Read each theorem with its stated hypotheses.

- [UniformTwoReserve](https://github.com/facebookresearch/atlas-lean/blob/dba722428ed5e446c35b5882e245a6f97d03cb72/MathlibExt/GameTheory/MechanismDesign/UniformTwoReserve.lean) ([PR #19117](https://github.com/facebookresearch/atlas-lean/pull/19117), merged into `main` on 2026-12-04 as commit `8e1289d5`; the link is the course snapshot of `main`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwoReserveRevenue_le`. This covers one specified environment, not the triangular-extremality conjecture.
