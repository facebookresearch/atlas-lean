# Inversion of a distribution function difference with an integrable quotient

Let $F$ and $G$ be the right-continuous distribution functions of probability laws on $\mathbb R$, with characteristic functions $f(t)=\int_{\mathbb R} e^{itx}\,dF(x)$ and $g(t)=\int_{\mathbb R} e^{itx}\,dG(x)$. Suppose the quotient

$$
q(t)=\frac{f(t)-g(t)}{-it}\quad(t\ne0),\qquad q(0)=0,
$$

is Lebesgue integrable on $\mathbb R$. Then for every $x\in\mathbb R$,

$$
F(x)-G(x)=\frac{1}{2\pi}\int_{\mathbb R} e^{-itx}q(t)\,dt.
$$

Neither law needs a finite mean, and $f$ and $g$ need not be integrable separately.

## Depends on

- [Characteristic function of a measure](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Properties of the distribution function of a random variable](../../../../../Probability/distributions/distribution-functions/properties-of-distribution-functions/distribution-function-properties.md)

## Proof depends on

- [Interval inversion of a characteristic function](../../../../../Probability/characteristic-functions/gil-pelaez-inversion-formula/char-fun-interval-inversion.md): keep both half-atom terms at the endpoints.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the difference of the two truncated integrands is bounded in modulus by $2|q|$ before the factor $1/(2\pi)$.
- [Riemann–Lebesgue lemma on $\mathbb R^n$](../../../../../Analysis/function-spaces/fourier-sobolev-spaces/riemann-lebesgue-on-euclidean-space.md): continuity and decay of the integral as a function of its frequency.

## Sources

- S. G. Bobkov, [*Proximity of probability distributions in terms of Fourier–Stieltjes transforms*](https://www-users.cse.umn.edu/~bobko001/papers/2016_Rus.Math.Surveys_Smoothing.pdf), Russian Mathematical Surveys 71:6 (2016), 1021–1079, §1, (1.1)–(1.2), p. 1022 (the inversion identity and its integrability hypothesis).
- Rick Durrett, [*Probability: Theory and Examples*](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), fifth edition, Cambridge University Press (2019), author’s version 5 of 11 January 2019, §3.3, Theorem 3.3.11 and proof, pp. 128–129 (interval inversion including endpoint atoms).

## Related topics

- [Fourier inversion for a difference of distribution functions](inversion-for-a-difference-of-distribution-functions.md): the version with zero means and separately integrable characteristic functions.
