# Admissibility of a polynomial exponential with eventually positive coefficients

Let $P$ be a polynomial with real coefficients. If $[z^n]e^{P(z)}>0$ for every sufficiently large integer $n$, then $e^{P(z)}$ is Hayman admissible at infinity.

## Depends on

- [Hayman admissibility for entire functions](entire-hayman-admissibility.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.1, Theorem VIII.5(iii), p. 568; infinite-radius case of Definition VIII.1, p. 565](https://ac.cs.princeton.edu/home/AC.pdf).

## Proof depends on

- [Geometric-mean window for quadratic and cubic angular scales](geometric-mean-angular-window.md)

## Expansion

For positive quadratic and cubic angular scales $A(r)$ and $C(r)$ with $C(r)^2/A(r)^3\to 0$ as $r\to\infty$, the geometric-mean choice gives a cutoff $\theta_0(r)$ for which $A(r)\theta_0(r)^2\to +\infty$ and $C(r)\theta_0(r)^3\to 0$. The remaining prerequisite is to derive uniform decay outside the central window from eventual positivity of the Taylor coefficients of $e^{P(z)}$, allowing signed coefficients in $P$.
