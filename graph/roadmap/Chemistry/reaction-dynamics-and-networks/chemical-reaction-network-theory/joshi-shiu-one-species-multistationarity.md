# Joshi–Shiu Classification of One-Species Multistationary Networks

A one-species mass-action network admits multiple positive steady states for some rate constants exactly when its arrow diagram contains the pattern right-left-right or left-right-left, and the maximum number of positive steady states is the maximal number of sign changes, by Descartes' rule of signs.

Let the network have one species $X$ and reactions $aX\to bX$ with $a,b\in\mathbb{Z}_{\ge 0}$ and $a\neq b$, with rate constants $\kappa_{a\to b}>0$. The mass-action equation is $\dot x=f_\kappa(x)=\sum_{a\to b}\kappa_{a\to b}(b-a)x^{a}$ on $x>0$, and since some reaction exists the only positive stoichiometric class is $(0,\infty)$. Let $a^{(1)}<\dots<a^{(r)}$ be the distinct reactant coefficients. The arrow diagram is the sequence $(\rho_1,\dots,\rho_r)$, where $\rho_i$ is right if every reaction with reactant $a^{(i)}X$ has $b>a^{(i)}$, left if every such reaction has $b<a^{(i)}$, and both if reactions of each kind occur. A sign assignment is a sequence $(s_1,\dots,s_r)\in\{+,-\}^r$ with $s_i=+$ when $\rho_i$ is right and $s_i=-$ when $\rho_i$ is left, and either sign when $\rho_i$ is both; let $T$ be the largest number of sign changes among all sign assignments.

**Theorem.** The maximum over $\kappa$ of the number of positive steady states of $\dot x=f_\kappa(x)$ equals $T$. In particular, the network is multistationary, meaning that some $\kappa$ yields at least two positive steady states, if and only if the arrow diagram contains a subsequence $(\rho_{i},\rho_{j},\rho_{k})$, $i<j<k$, of the form (right, left, right) or (left, right, left), where an entry equal to both may play the role of either right or left.

## Context

One-species networks are the smallest setting in which multistationarity can be decided completely; the classification gives a direct combinatorial test and serves as a building block for deciding multistationarity of larger networks through embedded subnetworks.

## Depends on

None.

## Proof depends on

None.

## Expansion

Grouping reactions by reactant coefficient gives $f_\kappa(x)=\sum_{i=1}^{r}C_ix^{a^{(i)}}$ with $C_i=\sum_{b}\kappa_{a^{(i)}\to b}(b-a^{(i)})$, which is positive for right, negative for left, and can be given any real value, of either sign, for both, by choosing the rate constants of the two kinds of reactions independently. Descartes' rule of signs bounds the number of positive roots of $f_\kappa$ by the number of sign changes of $(C_1,\dots,C_r)$, hence by $T$, since zero coefficients do not add changes. Conversely, for a fixed increasing exponent sequence and a fixed sign sequence with $T$ changes there are coefficient magnitudes for which the generalized polynomial has exactly $T$ distinct positive roots, for instance by choosing coefficients of widely separated orders of magnitude so that consecutive sign blocks produce separated roots. Needed sub-lemmas: Descartes' rule of signs for polynomials with arbitrary nonnegative integer exponents, the sharpness construction for a prescribed support and sign pattern, and the free realizability of the coefficient signs by rate constants.

## Sources

- B. Joshi and A. Shiu, Which small reaction networks are multistationary?, SIAM J. Appl. Dyn. Syst. 16 (2017) 802–833, [doi:10.1137/16M1069705](https://doi.org/10.1137/16M1069705)
