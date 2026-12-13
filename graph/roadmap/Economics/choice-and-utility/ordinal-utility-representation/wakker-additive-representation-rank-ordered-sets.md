# Additive representation on rank-ordered sets

Let $n \ge 3$, let $S = \{1, \dots, n\}$, fix a permutation $\rho$ of $S$ and a sign index $k \in \{0, \dots, n\}$, and let

$$C_{\rho, k} = \bigl\lbrace f \in \mathbb{R}^S : f(\rho(1)) \ge \dots \ge f(\rho(k)) \ge 0 \ge f(\rho(k+1)) \ge \dots \ge f(\rho(n)) \bigr\rbrace$$

endowed with the Euclidean subspace topology. For each $s \in S$, write $\Gamma_s = [0, \infty)$ if $s \in \{\rho(1), \dots, \rho(k)\}$ and $\Gamma_s = (-\infty, 0]$ if $s \in \{\rho(k+1), \dots, \rho(n)\}$ for the $s$-th coordinate projection of $C_{\rho, k}$. For a subset $A \subseteq S$ and $f, s \in \mathbb{R}^S$, write $f_A s_{-A} \in \mathbb{R}^S$ for the act agreeing with $f$ on $A$ and with $s$ on $S \setminus A$.

Let $\succsim$ be a binary relation on $C_{\rho, k}$ with strict part $\succ$ ($f \succ g \iff f \succsim g \text{ and not } g \succsim f$). Assume:

- *Weak order*: $\succsim$ is complete and transitive on $C_{\rho, k}$.
- *Continuity*: for every $g \in C_{\rho, k}$, the sets $\{f \in C_{\rho, k} : f \succsim g\}$ and $\{f \in C_{\rho, k} : g \succsim f\}$ are closed in $C_{\rho, k}$.
- *Strong monotonicity*: for all $f, g \in C_{\rho, k}$, if $f(s) \ge g(s)$ for all $s \in S$ and $f \ne g$, then $f \succ g$.
- *Coordinate independence on $C_{\rho, k}$*: for every subset $A \subseteq S$ and all $f_A s_{-A}, g_A s_{-A}, f_A t_{-A}, g_A t_{-A} \in C_{\rho, k}$,

    $$f_A s_{-A} \succsim g_A s_{-A} \iff f_A t_{-A} \succsim g_A t_{-A}.$$

**Theorem (Wakker 1989, *JME*, Section 7; Wakker 1989, Theorem III.6.6).** Under these hypotheses, there exist continuous, strictly increasing functions $V_s \colon \Gamma_s \to \mathbb{R}$ ($s \in S$) such that

$$f \succsim g \iff \sum_{s \in S} V_s\bigl(f(s)\bigr) \ge \sum_{s \in S} V_s\bigl(g(s)\bigr) \qquad \text{for all } f, g \in C_{\rho, k}.$$

Moreover, the additive representation $f \mapsto \sum_{s \in S} V_s(f(s))$ on $C_{\rho, k}$ is unique up to a positive affine transformation (equivalently, any other continuous additive family $(W_s)_{s \in S}$ representing $\succsim$ on $C_{\rho, k}$ satisfies $W_s = \alpha V_s + \beta_s$ for a single $\alpha > 0$ and constants $\beta_s \in \mathbb{R}$).

## Depends on

- [Rational preference relation](../preference-relations-and-choice/preference.md)
- [Utility representation of a preference](represents.md)

## Expansion

- Cover $C_{\rho, k}$ by comonotonic Cartesian sub-products $E_h = \prod_{s \in S} E_s^h \subseteq C_{\rho, k}$ anchored at acts $h \in C_{\rho, k}$ (where adjacent coordinates stay separated by $h$'s values and by $0$ at the sign boundary), so each factor $E_s^h$ is a connected, separable interval in $\Gamma_s$ (Wakker 1989 *JME*, Section 7.1, Lemmas 7.2–7.4).
- On each $E_h$ with at least three nondegenerate coordinates, coordinate independence on $C_{\rho, k}$ becomes unrestricted coordinate independence, and strong monotonicity makes every nondegenerate coordinate essential; apply Debreu's (1960, Theorem 3) topological additive-representation theorem on $E_h$ to obtain continuous, strictly increasing local additive value functions $(V_s^h)_{s \in S}$, unique up to a common positive affine transformation (Wakker 1989 *JME*, Proposition 7.1).
- Use coordinate independence on $C_{\rho, k}$ on overlapping sub-products $E_h \cap E_{h'}$ to fix a single common scale and compatible location constants across all $h$, gluing the local functions into a global continuous additive representation $\sum_{s \in S} V_s(f(s))$ on $C_{\rho, k}$ unique up to a positive affine transformation (Wakker 1989 *JME*, Section 7.2, Lemma 7.5; Wakker 1989 book, Theorem III.6.6).

## Sources

- Peter Wakker, "Continuous subjective expected utility with non-additive probabilities", *Journal of Mathematical Economics* 18(1):1–27, 1989, [doi:10.1016/0304-4068(89)90002-5](https://doi.org/10.1016/0304-4068(89)90002-5), Section 4 (Definition 4.3, comonotonic coordinate independence, p. 6) and Section 7 (Proposition 7.1 and Lemma 7.5, pp. 13–16, proving the continuous additive representation on a rank-ordered set by covering it with comonotonic Cartesian products $E_h$ and applying Debreu 1960 Theorem 3).
- Peter P. Wakker, *Additive Representations of Preferences*, Theory and Decision Library, Springer, 1989, [doi:10.1007/978-94-015-7815-8](https://doi.org/10.1007/978-94-015-7815-8), Theorem III.6.6 (additive representation on rank-ordered sets, as applied to sign-comonotonic cones in Wakker and Tversky 1993, Appendix A2).
- Gerard Debreu, "Topological methods in cardinal utility theory", in *Mathematical Methods in the Social Sciences* (1960), reprinted in *Mathematical Economics: Twenty Papers of Gerard Debreu*, Cambridge University Press, pp. 120–132, [doi:10.1017/ccol052123736x.010](https://doi.org/10.1017/ccol052123736x.010), Theorem 3 (additive representation on connected separable products with at least three essential coordinates).
