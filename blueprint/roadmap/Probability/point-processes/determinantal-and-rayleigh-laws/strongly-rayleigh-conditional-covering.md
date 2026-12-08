# Conditional covering for finite strongly Rayleigh laws

Let $X$ have a strongly Rayleigh law on $\{0,1\}^F$ for a finite set $F$, and let $i\in F$ have $0<\mathbb P(X_i=1)<1$. For $b\in\{0,1\}$ let $X^{(b)}$ have the conditional law of the remaining coordinates given $X_i=b$. There is a coupling in which $X^{(0)}\ge X^{(1)}$ coordinatewise and

$$
\sum_{j\in F\setminus\{i\}}\bigl(X^{(0)}_j-X^{(1)}_j\bigr)\le 1
$$

almost surely. In particular, the conditional means of every remaining coordinate are ordered, and their differences sum to at most one.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md): the finite strongly Rayleigh condition.

## Proof

Apply the stochastic covering property of a finite strongly Rayleigh law, as stated by Pemantle and Peres, to the conditioned set $\{i\}$. The configuration $1$ covers $0$ on that set, so the conditional law on the complement given $0$ covers the conditional law given $1$. By definition this supplies the indicated coupling. The final assertion follows by taking expectations in the coordinatewise ordering and the sum bound. The strict inequalities on the conditioning probability ensure that both conditional laws are defined.

## Sources

- R. Pemantle and Y. Peres, *Concentration of Lipschitz functionals of determinantal and other strong Rayleigh measures*, [arXiv:1108.0687v2](https://arxiv.org/abs/1108.0687v2), §2, Definition 2.1 and Proposition 2.2 (the coupling and its availability for strongly Rayleigh laws).
