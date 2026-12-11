# Comparative naivete: underdemand for commitment, overvaluation and alignment

*Setting.* Let $C$ be a compact metrizable space of outcomes, $\Delta(C)$ the set of Borel probability measures on $C$, and $\mathcal K$ the family of nonempty compact subsets of $\Delta(C)$ (menus). An *expected-utility function* is a continuous $u : \Delta(C) \to \mathbb R$ with $u(\alpha p + (1-\alpha) q) = \alpha u(p) + (1-\alpha) u(q)$; it is *nontrivial* if it is not constant; $u \approx v$ means $u$ is a positive affine transformation of $v$; and $B_u(x) = \arg\max_{p \in x} u(p)$. The primitives are a preference $\succsim$ on $\mathcal K$ and a choice function $\mathsf{ch} : \mathcal K \to \Delta(C)$. A *Strotz representation* of $(\succsim, \mathsf{ch})$ is a triple $(u, v, \hat v)$ of nontrivial expected-utility functions such that $U(x) = \max_{p \in B_{\hat v}(x)} u(p)$ represents $\succsim$ and $\mathsf{ch}(x) \in B_u(B_v(x))$ for every menu $x$. The individual is *naive* if $x \succsim \{\mathsf{ch}(x)\}$ for every menu $x$, and *sophisticated* if $x \sim \{\mathsf{ch}(x)\}$ for every menu $x$. For expected-utility functions $u, v, \hat v$, $\hat v$ is *more $u$-aligned* than $v$, written $\hat v \gg_u v$, if $\hat v \approx \alpha u + (1-\alpha) v$ for some $\alpha \in [0, 1]$ or $v \approx -u$.

For two individuals $i = 1, 2$ with primitives $(\succsim_i, \mathsf{ch}_i)$, Individual 1 is *more naive* than Individual 2 if, for every menu $x$ and lottery $p$, $x \succ_2 \{p\} \succ_2 \{\mathsf{ch}_2(x)\}$ implies $x \succ_1 \{p\} \succ_1 \{\mathsf{ch}_1(x)\}$. For a Strotz representation $(u, v, \hat v)$ the *overvaluation* of a menu $x$ is $OV(x) = \max_{p \in B_{\hat v}(x)} u(p) - \max_{p \in B_v(x)} u(p)$.

**Theorem.** Suppose $(\succsim_1, \mathsf{ch}_1)$ and $(\succsim_2, \mathsf{ch}_2)$ are naive and have Strotz representations $(u, v_1, \hat v_1)$ and $(u, v_2, \hat v_2)$ with the same $u$. Then the following are equivalent:

1. Individual 1 is more naive than Individual 2;
2. $OV_1(x) \ge OV_2(x)$ for every menu $x$;
3. $\hat v_1 \gg_u \hat v_2 \gg_u v_2 \gg_u v_1$, or $\hat v_2 \approx v_2$ (Individual 2 is sophisticated).

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

The source derives the theorem as a corollary of its stochastic Theorems 4 and 5 (Section 4 and Appendix C, Lemmas C.2–C.4).

## Sources

- D. S. Ahn, R. Iijima, Y. Le Yaouanq and T. Sarver, "Behavioural characterizations of naivete for time-inconsistent preferences", *Review of Economic Studies* 86(6) (2019), 2319–2355, <https://doi.org/10.1093/restud/rdy076>, Section 3.3, Definitions 4–5 and Theorem 2 (pp. 2333–2335).
