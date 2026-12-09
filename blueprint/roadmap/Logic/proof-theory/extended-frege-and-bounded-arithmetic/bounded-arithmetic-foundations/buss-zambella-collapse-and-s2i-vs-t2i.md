# Buss–Zambella provable PH collapse and Krajíček's theorem for S^i_2 = T^i_2

If $T^i_2 = S^{i+1}_2$ ($i \ge 1$), then $T^i_2 = S_2$ and $T^i_2$ proves $\mathrm{PH}$ collapses to $\mathcal{B}(\Sigma^p_{i+2})$ and $\Sigma^p_{i+1}/\mathrm{poly}$; $S_2$ is finitely axiomatizable iff $S_2$ proves $\mathrm{PH}$ collapses, whereas $S^i_2 = T^i_2$ yields $\mathrm{P}^{\Sigma^p_i[\log]} = \mathrm{P}^{\Sigma^p_i}$.

Let $i \ge 1$ be an integer.

**Theorem (Buss; Zambella; Krajíček).**

1. *Provable collapse from $T^i_2 = S^{i+1}_2$ (Buss 1995; Zambella 1996):* If $T^i_2 = S^{i+1}_2$, then $T^i_2 = S_2$ (the entire bounded arithmetic hierarchy collapses to $T^i_2$), and $T^i_2$ itself proves that the polynomial hierarchy collapses to $\Sigma^p_{i+3}$, to the Boolean hierarchy $\mathcal{B}(\Sigma^p_{i+2})$ over $\Sigma^p_{i+2}$, and to $\Sigma^p_{i+1}/\mathrm{poly}$ (independently established by Zambella 1996).
2. *Characterization of finite axiomatizability (Buss 1995):* $S_2$ is finitely axiomatizable if and only if $S_2$ proves that the polynomial hierarchy collapses (that is, $S_2$ proves $\Sigma^b_{k+1} = \Pi^b_{k+1}$ for some $k \ge 1$).
3. *Consequence of $S^i_2 = T^i_2$ (Krajíček 1993):* If $S^i_2 = T^i_2$ ($i \ge 1$), then $\mathrm{P}^{\Sigma^p_i[O(\log n)]} = \mathrm{P}^{\Sigma^p_i}$ (equivalently $\le^p_{tt}(\Sigma^p_i) = \le^p_T(\Sigma^p_i)$); whether $S^i_2 = T^i_2$ alone implies a collapse of $\mathrm{PH}$ is open, whereas $S^i_2 = S^{i+1}_2$ immediately entails $T^i_2 = S^{i+1}_2$ and therefore collapses $\mathrm{PH}$.

**Proof sketch.** For (1), Buss formalizes the combinatorial KPT witnessing argument on quantified Boolean formulas inside $T^i_2$ itself, obtaining $T^i_2$-provable $\mathcal{B}(\Sigma^b_{i+2})$ definitions for every $\Sigma^b_{i+2}$-formula; this collapses all higher bounded formulas into $\mathcal{B}(\Sigma^b_{i+2})$, from which $\Sigma^b_k\text{-}\mathrm{IND}$ follows for every $k$, proving $T^i_2 = S_2$. Part (2) follows immediately since provable collapse of $\mathrm{PH}$ in $S_2$ reduces all bounded induction axioms to a single finite level $T^k_2$. For (3), Krajíček witnesses $\Sigma^b_{i+1}$ consequences via bounded-query oracle classes ($O(\log n)$ queries for $S^i_2$ vs. polynomially many queries for $T^i_2$).

## Depends on

- [Krajíček–Pudlák–Takeuti collapse theorem](krajicek-pudlak-takeuti-collapse-theorem.md)
- [Hierarchy inclusions between S^i_2 and T^i_2](inclusions-between-s2i-and-t2i.md)

## Proof depends on

- [Krajíček–Pudlák–Takeuti collapse theorem](krajicek-pudlak-takeuti-collapse-theorem.md)
- [Buss's conservation theorem for S^{i+1}_2 over T^i_2](buss-conservation-s2-over-t2.md)

## Sources

- S. R. Buss, "Relating the bounded arithmetic and polynomial time hierarchies", *Annals of Pure and Applied Logic* 75(1–2):67–77, 1995, [doi:10.1016/0168-0072(94)00057-A](https://doi.org/10.1016/0168-0072(94)00057-A), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/collapseBAPH/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/collapseBAPH/paper.pdf) (Abstract, Section 1, and Theorems 2–5: $T^i_2 = S^{i+1}_2 \implies T^i_2 = S_2$ and provable collapse to $\Sigma^p_{i+3}$, $\mathcal{B}(\Sigma^p_{i+2})$, and $\Sigma^p_{i+1}/\mathrm{poly}$; finite axiomatizability of $S_2$ iff $S_2$ proves $\mathrm{PH}$ collapses; discussion of $S^i_2 = T^i_2$).
- D. Zambella, "Notes on polynomially bounded arithmetic", *Journal of Symbolic Logic* 61(3):942–966, 1996, [doi:10.2307/2275794](https://doi.org/10.2307/2275794) (independent discovery of the main provable-collapse results).
- J. Krajíček, "Fragments of bounded arithmetic and bounded query classes", *Transactions of the American Mathematical Society* 338(2):587–598, 1993, [doi:10.1090/S0002-9947-1993-1097170-7](https://doi.org/10.1090/S0002-9947-1993-1097170-7) (Theorem 3.2: $S^i_2 = T^i_2$ implies $\le^p_{tt}(\Sigma^p_i) = \le^p_T(\Sigma^p_i)$).
