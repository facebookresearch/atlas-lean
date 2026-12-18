# Honl-London Rotational Line-Strength Sum Rule

Rotational line-strength factors of dipole transitions between symmetric-top or diatomic levels are squared 3j-symbols, and their orthogonality forces the strengths out of any fixed lower level, summed over the branches, to equal its degeneracy.

Let $J', J'' \ge 0$ be total angular momenta with molecule-fixed projections $K', K''$ satisfying $|K'| \le J'$, $|K''| \le J''$, and let $q = K' - K'' \in \{-1, 0, 1\}$ be the spherical component of the molecule-fixed transition moment. Define the Honl-London factor

$$
S(J',K';J'',K'') = \sum_{M',M''}\sum_{p=-1}^{1}\left|\langle J'K'M'|D^{1\,*}_{pq}|J''K''M''\rangle\right|^2 = (2J'+1)(2J''+1)\begin{pmatrix} J' & 1 & J'' \\ -K' & q & K'' \end{pmatrix}^2,
$$

where $D^1$ is the rank-one Wigner rotation matrix and $|JKM\rangle$ the normalized symmetric-top functions. Then for fixed $J'', K''$ and fixed $q$,

$$
\sum_{J' = J''-1}^{J''+1} S(J', K''+q; J'', K'') = 2J'' + 1,
$$

with terms having $J' < |K''+q|$ or $J' < 0$ omitted (they vanish), and symmetrically $\sum_{J''} S(J',K';J'',K'-q) = 2J'+1$ for fixed $J', K'$. For a parallel band ($q = 0$, $K' = K'' = K$) and $J'' \ge \max(1, |K|)$ this gives the explicit R, Q, P factors

$$
S_R = \frac{(J''+1)^2 - K^2}{J''+1}, \qquad S_Q = \frac{(2J''+1)K^2}{J''(J''+1)}, \qquad S_P = \frac{J''^2 - K^2}{J''},
$$

whose sum is $2J''+1$.

## Context

Honl-London factors give the relative intensities of the P, Q and R branches in electronic and vibrational bands, and the sum rule fixes their normalization so that each level's total transition strength is proportional to its degeneracy. Conflicting normalizations in the literature are reconciled by this rule.

## Depends on

None.

## Proof depends on

None.

## Expansion

The integral of three Wigner functions gives $\langle J'K'M'|D^{1*}_{pq}|J''K''M''\rangle = \pm\sqrt{(2J'+1)(2J''+1)}$ times the product of a 3j-symbol in the $M$'s and one in the $K$'s. Summing the squared $M$-symbol over $M', M'', p$ gives $1$, which yields the 3j form of $S$. The orthogonality relation $\sum_{j_3}(2j_3+1)\begin{pmatrix} j_1 & j_2 & j_3 \\ m_1 & m_2 & m_3\end{pmatrix}^2 = 1$ for fixed $m_1, m_2$, together with the permutation symmetry of squared 3j-symbols, gives the sum rule; the explicit parallel-band values follow from closed forms of $\begin{pmatrix} J' & 1 & J'' \\ -K & 0 & K\end{pmatrix}$. Prerequisites: Wigner $D$-functions and their triple-product integral, 3j-symbol orthogonality and symmetry, and closed forms of 3j-symbols with one angular momentum equal to one.

## Sources

- H. Honl, F. London, Uber die Intensitaten der Bandenlinien, Z. Phys. 33, 803-809 (1925), [doi:10.1007/BF01328367](https://doi.org/10.1007/BF01328367)
- A. Hansson, J. K. G. Watson, A comment on Honl-London factors, J. Mol. Spectrosc. 233, 169-173 (2005), [doi:10.1016/j.jms.2005.06.009](https://doi.org/10.1016/j.jms.2005.06.009)
