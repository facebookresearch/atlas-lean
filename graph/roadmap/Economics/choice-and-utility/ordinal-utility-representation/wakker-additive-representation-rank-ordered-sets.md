# Additive representation on rank-ordered sets

On a sign-comonotonic set that contains both gains and losses, a continuous, strongly monotone weak order satisfying coordinate independence has a continuous additive representation, unique up to a common positive affine transformation.

Let $n \ge 3$, let $S = \{1, \dots, n\}$, fix a permutation $\rho$ of $S$ and a sign index $k$ with $0 < k < n$, and let

$$C_{\rho, k} = \bigl\lbrace f \in \mathbb{R}^S : f(\rho(1)) \ge \dots \ge f(\rho(n)),\ f(\rho(j)) \ge 0 \text{ for } j \le k,\ f(\rho(j)) \le 0 \text{ for } j > k \bigr\rbrace$$

endowed with the Euclidean subspace topology. Because $0 < k < n$, the set $C_{\rho, k}$ is the product of two nonempty rank-ordered sets: the ranked gains on the positions $\rho(1), \dots, \rho(k)$ and the ranked losses on the positions $\rho(k+1), \dots, \rho(n)$. For each $s \in S$, write $\Gamma_s = [0, \infty)$ if $s \in \{\rho(1), \dots, \rho(k)\}$ and $\Gamma_s = (-\infty, 0]$ if $s \in \{\rho(k+1), \dots, \rho(n)\}$ for the $s$-th coordinate projection of $C_{\rho, k}$. For a subset $A \subseteq S$ and acts $f, p \in \mathbb{R}^S$, write $f_A p_{-A} \in \mathbb{R}^S$ for the act agreeing with $f$ on $A$ and with $p$ on $S \setminus A$.

Let $\succsim$ be a binary relation on $C_{\rho, k}$ with strict part $\succ$ ($f \succ g \iff f \succsim g \text{ and not } g \succsim f$). Assume:

- *Weak order*: $\succsim$ is complete and transitive on $C_{\rho, k}$.
- *Continuity*: for every $g \in C_{\rho, k}$, the sets $\{f \in C_{\rho, k} : f \succsim g\}$ and $\{f \in C_{\rho, k} : g \succsim f\}$ are closed in $C_{\rho, k}$.
- *Strong monotonicity*: for all $f, g \in C_{\rho, k}$, if $f(s) \ge g(s)$ for all $s \in S$ and $f \ne g$, then $f \succ g$.
- *Coordinate independence on $C_{\rho, k}$*: for every subset $A \subseteq S$ and all $f_A p_{-A}, g_A p_{-A}, f_A q_{-A}, g_A q_{-A} \in C_{\rho, k}$,

    $$f_A p_{-A} \succsim g_A p_{-A} \iff f_A q_{-A} \succsim g_A q_{-A}.$$

**Theorem (Chateauneuf–Wakker 1993, Theorem C.6).** Under these hypotheses, there exist continuous, strictly increasing functions $V_s \colon \Gamma_s \to \mathbb{R}$ ($s \in S$) such that

$$f \succsim g \iff \sum_{s \in S} V_s\bigl(f(s)\bigr) \ge \sum_{s \in S} V_s\bigl(g(s)\bigr) \qquad \text{for all } f, g \in C_{\rho, k}.$$

Moreover, the additive representation $f \mapsto \sum_{s \in S} V_s(f(s))$ on $C_{\rho, k}$ is unique up to a positive affine transformation (equivalently, any other continuous additive family $(W_s)_{s \in S}$ representing $\succsim$ on $C_{\rho, k}$ satisfies $W_s = \alpha V_s + \beta_s$ for a single $\alpha > 0$ and constants $\beta_s \in \mathbb{R}$).

The sign index is restricted to $0 < k < n$; for $k = n$ or $k = 0$ the conclusion above is not asserted.

## Depends on

- [Rational preference relation](../preference-relations-and-choice/preference.md)
- [Utility representation of a preference](represents.md)

## Expansion

- Structure: after relabeling coordinates by $\rho$, $C_{\rho, k} = E^1 \times E^2$ with $E^1 = \{x \in [0, \infty)^k : x_1 \ge \dots \ge x_k\}$ and $E^2 = \{y \in (-\infty, 0]^{n-k} : y_1 \ge \dots \ge y_{n-k}\}$, a product of two rank-ordered sets; the Euclidean topologies on $[0, \infty)$ and $(-\infty, 0]$ are the connected order topologies, and for $n \ge 3$ coordinate independence on $C_{\rho, k}$ contains the independence condition that serves as the additivity axiom (Chateauneuf–Wakker 1993, Section 2, p. 527).
- Local representations: every interior point of $C_{\rho, k}$ lies in an open cube inside $C_{\rho, k}$, which is a connected full product on which strong monotonicity makes all $n \ge 3$ coordinates essential, so Debreu's (1960, Theorem 3) additive-representation theorem gives a continuous local additive representation there (Chateauneuf–Wakker 1993, Section 2, p. 527, and Corollary 2.3).
- Global representation on the interior: the interior of $C_{\rho, k}$, its sections $\{x : x_i = s_i\}$ and its indifference classes are connected, as for single rank-ordered sets (Chateauneuf–Wakker 1993, Lemma C.3, p. 541, and the proof of Theorem C.6, p. 543), so the local representations fit together into one continuous additive representation on the interior, unique up to a common positive affine transformation (Chateauneuf–Wakker 1993, Structural Assumption 2.1 and Theorem 2.2, p. 526).
- Boundary: every boundary act of $C_{\rho, k}$ is a limit of interior acts, and for a product of two rank-ordered sets every alternative is matched to interior or lower-order matched alternatives, so the additive value functions extend with finite values to all of $C_{\rho, k}$ and the extended representation is continuous and unique up to a common positive affine transformation (Chateauneuf–Wakker 1993, Theorem 3.3, p. 532, and the proof of Theorem C.6, p. 543).
- Strict increase: for $a < b$ in $\Gamma_s$ with $s = \rho(j)$, take the act $f$ that equals $a$ at $s$, equals $\max(b, 0)$ at the positions ranked above $s$, equals $\min(a, 0)$ at the positions ranked below $s$; then $f$ and $b_{\{s\}} f_{-\{s\}}$ both lie in $C_{\rho, k}$, strong monotonicity gives $b_{\{s\}} f_{-\{s\}} \succ f$, and so $V_s(b) > V_s(a)$.

## Remarks

The source's claims beyond the statement above.

For $k = n$ or $k = 0$ the set $C_{\rho, k}$ is a single rank-ordered set of gains or of losses. On a single rank-ordered set the same hypotheses yield continuous additive value functions after the extreme alternatives are removed (Chateauneuf–Wakker 1993, Lemma C.4 and Corollary C.5, p. 542), and at boundary alternatives additive value functions can be driven to infinity (Chateauneuf–Wakker 1993, Section 3, p. 529). Wakker and Tversky (1993, Appendix A2, pp. 168–170) treat these two cones in the cumulative prospect theory representation with tradeoff consistency instead of the additive theorem.

## Sources

- Alain Chateauneuf and Peter Wakker, *From local to global additive representation*, *Journal of Mathematical Economics* 22:523–545, 1993, [doi:10.1016/0304-4068(93)90002-3](https://doi.org/10.1016/0304-4068(93)90002-3), Section 2 (Structural Assumption 2.1 and Theorem 2.2, p. 526; the additivity axioms and Corollary 2.3, p. 527), Section 3 (additive value functions driven to infinity at the boundary, p. 529; Theorem 3.3, p. 532) and Appendix C (Lemma C.3, p. 541; Lemma C.4 and Corollary C.5, p. 542, a single rank-ordered set without its extreme alternatives; Theorem C.6 and its proof, p. 543, products of two rank-ordered sets).
- Peter Wakker and Amos Tversky, *An axiomatization of cumulative prospect theory*, *Journal of Risk and Uncertainty* 7(2):147–175, 1993, [doi:10.1007/bf01065812](https://doi.org/10.1007/bf01065812), Appendix A2, p. 170 (applies Theorem C.6 and Remark C.7 of Chateauneuf and Wakker, cited in their working-paper version, to the sign-comonotonic sets on which both gains and losses are essential).
- Gerard Debreu, *Topological methods in cardinal utility theory*, in *Mathematical Methods in the Social Sciences* (1960), reprinted in *Mathematical Economics: Twenty Papers of Gerard Debreu*, Cambridge University Press, pp. 120–132, [doi:10.1017/ccol052123736x.010](https://doi.org/10.1017/ccol052123736x.010), Theorem 3 (additive representation on connected separable products with at least three essential coordinates) (not read; unverified).
- Peter C. Fishburn, *Utility Theory for Decision Making*, Wiley, 1970, [DTIC AD0708563](https://apps.dtic.mil/sti/pdfs/AD0708563.pdf), Section 5.4, Theorem 5.5, pp. 71–72 (Debreu's additive representation for $n \ge 3$ connected separable factors that are all essential, with continuous additive value functions unique up to similar positive linear transformations).
