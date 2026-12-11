# Quadratic saddle estimate with a straight central segment

For each $n$, let $C_n$ be an oriented piecewise smooth contour from $A_n$ to $B_n$. Let $f_n$ be holomorphic on an open set containing the image of $C_n$, and put $F_n=e^{f_n}$. Let $\zeta_n$ be a simple saddle of $|F_n|$, so that $f_n'(\zeta_n)=0$ and $q_n=|f_n''(\zeta_n)|>0$. Choose $\phi_n$ with $f_n''(\zeta_n)=q_ne^{i\phi_n}$.

Let the central piece $C_n^{(0)}$ be parametrised by $z=\zeta_n+\epsilon_n i e^{-i\phi_n/2}x$, with $x$ increasing from $-u_n$ to $v_n$, where $\epsilon_n\in\{-1,1\}$ and $u_n,v_n>0$. Assume that $\sqrt{q_n}u_n$ and $\sqrt{q_n}v_n$ both tend to $+\infty$, that $f_n(z)-f_n(\zeta_n)-\tfrac12 f_n''(\zeta_n)(z-\zeta_n)^2=o(1)$ uniformly on $C_n^{(0)}$, and that the sum of the integrals over the two remaining pieces is $o(\int_{C_n}F_n(z)\,dz)$. Then

$$\frac{1}{2\pi i}\int_{C_n}F_n(z)\,dz\sim\epsilon_n e^{-i\phi_n/2}\frac{e^{f_n(\zeta_n)}}{\sqrt{2\pi q_n}}.$$

## Depends on

- [Saddle of a holomorphic modulus](modulus-saddle.md)

## Proof depends on

- [Gaussian integral](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.3, Theorem VIII.3 and its descending-line case of (18), Eqs. (14)–(19), pp. 551–553](https://ac.cs.princeton.edu/home/AC.pdf).

## Expansion

Formalize the straight-segment case of Theorem VIII.3, including the contour orientation in (18)–(19).
