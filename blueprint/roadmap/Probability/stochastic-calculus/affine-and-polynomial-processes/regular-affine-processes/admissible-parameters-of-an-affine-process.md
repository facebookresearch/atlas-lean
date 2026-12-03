# Admissible parameters of an affine process

Let $D = \mathbb{R}_+^m \times \mathbb{R}^n$, $d = m + n$, $I = \{1, \dots, m\}$, $J = \{m + 1, \dots, d\}$, and for $i \in I$ let
$I(i) = I \setminus \{i\}$, $J(i) = \{i\} \cup J$ and $\mathrm{Id}(i)$ the $m \times m$ matrix with $\mathrm{Id}(i)_{kl} = \delta_{ik}\delta_{kl}$. Let
$\chi = (\chi_1, \dots, \chi_d) : \mathbb{R}^d \to [-1, 1]^d$ be the truncation function $\chi_k(\xi) = 0$ if $\xi_k = 0$ and
$\chi_k(\xi) = (1 \wedge |\xi_k|)\,\xi_k/|\xi_k|$ otherwise; for an index set $K$ write $\chi_K = (\chi_k)_{k \in K}$, and for a matrix $\alpha$ write
$\alpha_{KL} = (\alpha_{kl})_{k \in K, l \in L}$. Let $\mathrm{Sem}_d$ be the cone of symmetric positive semidefinite $d \times d$ matrices.

Parameters $(a, \alpha, b, \beta, c, \gamma, m, \mu)$ are *admissible* if

1. $a \in \mathrm{Sem}_d$ with $a_{II} = 0$ (hence $a_{IJ} = 0$ and $a_{JI} = 0$);
2. $\alpha = (\alpha_1, \dots, \alpha_m)$ with $\alpha_i \in \mathrm{Sem}_d$ and $\alpha_{i, II} = \alpha_{i, ii}\,\mathrm{Id}(i)$ for all $i \in I$;
3. $b \in D$;
4. $\beta \in \mathbb{R}^{d \times d}$ with $\beta_{IJ} = 0$ and $\beta_{iI(i)} \in \mathbb{R}_+^{m-1}$ for all $i \in I$ (so $\beta_{II}$ has nonnegative off-diagonal
   entries);
5. $c \in \mathbb{R}_+$ and $\gamma \in \mathbb{R}_+^m$;
6. $m$ is a Borel measure on $D \setminus \{0\}$ with

    $$
    \int_{D\setminus\{0\}}\bigl(\langle\chi_I(\xi), \mathbf 1\rangle + \|\chi_J(\xi)\|^2\bigr)m(d\xi) < \infty;
    $$

7. $\mu = (\mu_1, \dots, \mu_m)$, where each $\mu_i$ is a Borel measure on $D \setminus \{0\}$ with

    $$
    \int_{D\setminus\{0\}}\bigl(\langle\chi_{I(i)}(\xi), \mathbf 1\rangle + \|\chi_{J(i)}(\xi)\|^2\bigr)\mu_i(d\xi) < \infty.
    $$

## Depends on

None. Every notion the statement uses is defined on this page.

## Proof depends on

None. The parenthetical consequence of condition 1 is elementary: a positive semidefinite matrix whose diagonal block $a_{II}$ vanishes has $a_{IJ} = 0$ and $a_{JI} = 0$.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *The Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 2: the notation before Definition 2.6 (index sets, the truncation function (2.3)) and Definition 2.6, conditions (2.4)–(2.11).
