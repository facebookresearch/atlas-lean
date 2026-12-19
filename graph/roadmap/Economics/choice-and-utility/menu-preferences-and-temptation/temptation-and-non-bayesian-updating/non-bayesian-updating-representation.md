# Axiomatization of non-Bayesian updating with temptation

*Setting.* Let $X$ be a compact metric space of outcomes and $\Delta(X)$ its Borel probability measures with the topology of weak convergence. Let $S_1$ and $S_2$ be nonempty finite sets of states resolved at times 1 and 2. An *act* is a map $f : S_2 \to \Delta(X)$; a *menu* is a closed nonempty subset of $\Delta(X)^{S_2}$, and $\mathcal M(S_2)$, the set of menus, carries the Hausdorff metric. A *contingent menu* is a map $F : S_1 \to \mathcal M(S_2)$; $\mathcal C = \mathcal M(S_2)^{S_1}$ is the set of contingent menus, and $R$ is a preference relation on $\mathcal C$: $F \mathrel{R} G$ means that $F$ is weakly preferred to $G$, $F \sim G$ means $F \mathrel{R} G$ and $G \mathrel{R} F$, and $F \succ G$ means $F \mathrel{R} G$ and not $G \mathrel{R} F$. Menus are mixed by

$$\lambda M + (1-\lambda) N = \{\lambda f + (1-\lambda) g : f \in M, g \in N\}$$

and contingent menus statewise; $(F \cup G)(s_1) = F(s_1) \cup G(s_1)$; an outcome or a menu of lotteries $L \subseteq \Delta(X)$ is identified with the contingent menu equal to it (as constant acts) in every state. For an act $f$ and $s_2 \in S_2$, $f_{-s_2}$ is its restriction to $S_2 \setminus \{s_2\}$; $(s_1, s_2)$ is *null* if $F' \sim F$ whenever $F'(s'_1) = F(s'_1)$ for all $s'_1 \ne s_1$ and $\{f'_{-s_2} : f' \in F'(s_1)\} = \{f_{-s_2} : f \in F(s_1)\}$. For a lottery $\ell$ and an act $f$, $\ell s_2 f$ is the act equal to $\ell$ at $s_2$ and to $f$ elsewhere, and $L s_2 M = \{\ell s_2 f : \ell \in L, f \in M\}$; $(F_{-s_1}, M)$ is the contingent menu equal to $M$ at $s_1$ and to $F$ elsewhere.

The axioms:

1. Order: $R$ is complete and transitive.
2. Continuity: $\{F : F \mathrel{R} G\}$ and $\{F : G \mathrel{R} F\}$ are closed.
3. Independence: for $0 < \lambda \le 1$, $F \mathrel{R} G$ iff $\lambda F + (1-\lambda) F' \mathrel{R} \lambda G + (1-\lambda) F'$.
4. Nondegeneracy: $x \succ y$ for some outcomes $x, y$.
5. Set-betweenness: for every $s_1$ and all $F, G$ with $F(s'_1) = G(s'_1)$ for $s'_1 \ne s_1$, $F \mathrel{R} G$ implies $F \mathrel{R} F \cup G \mathrel{R} G$.
6. Strategic rationality for lotteries: for menus of lotteries $L', L$, $L' \mathrel{R} L$ implies $L' \sim L' \cup L$.
7. State independence: for every non-null $(s_1, s_2)$, $L' \mathrel{R} L$ iff $(F_{-s_1}, L' s_2 F(s_1)) \mathrel{R} (F_{-s_1}, L s_2 F(s_1))$.
8. $S_1$-full support: for every $s_1$ there are $F', F$ with $F' \not\sim F$ and $F'(s'_1) = F(s'_1)$ for every $s'_1 \ne s_1$.

A *representation* is a tuple $(u, p_1, \{p(\cdot \mid s_1)\}, \{q(\cdot \mid s_1)\}, a)$ where $u : \Delta(X) \to \mathbb R$ is mixture linear, continuous and nonconstant; $p_1$ is a probability on $S_1$ with full support; $p(\cdot \mid s_1)$ and $q(\cdot \mid s_1)$ are probabilities on $S_2$ with $q(\cdot \mid s_1)$ absolutely continuous with respect to $p(\cdot \mid s_1)$; and $a : S_1 \to [0, \infty)$, such that $R$ is represented by $\mathcal U(F) = \sum_{s_1} p_1(s_1)\, \mathcal U(F(s_1); s_1)$ with

$$\mathcal U(F(s_1); s_1) = \max_{f \in F(s_1)} \Big\{ \int_{S_2} u(f)\, dp(\cdot \mid s_1) + a(s_1) \int_{S_2} u(f)\, dq(\cdot \mid s_1) \Big\} - \max_{f' \in F(s_1)} a(s_1) \int_{S_2} u(f')\, dq(\cdot \mid s_1).$$

**Theorem.** $R$ satisfies Axioms 1–8 if and only if it admits such a representation.

## Sources

- L. G. Epstein, "An axiomatic model of non-Bayesian updating", *Review of Economic Studies* 73(2) (2006), 413–436, <https://doi.org/10.1111/j.1467-937X.2006.00381.x>, Section 2.1 (primitives, footnote 8), Section 2.2 ((4)–(6) and the regularity conditions Reg1–Reg4), Section 3.1 (Axioms 1–8, nullity and the notation (15)) and Section 3.2 (Theorem 1). 417–425.
