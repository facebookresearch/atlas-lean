# Maccheroni–Marinacci strong law of large numbers for capacities

For random variables that are independent and identically distributed with respect to a totally monotone continuous capacity, sample averages almost surely have their limit inferior and limit superior between the lower and upper Choquet expectations, a frequentist reading of ambiguous beliefs.

**Setting.** Let $(\Omega,\mathcal{F})$ be a measurable space and $\nu$ a capacity on $\mathcal{F}$ that is totally monotone, meaning

$$
\nu\Bigl(\bigcup_{i=1}^{n}A_i\Bigr)\ge\sum_{\emptyset\neq I\subseteq\{1,\dots,n\}}(-1)^{|I|+1}\nu\Bigl(\bigcap_{i\in I}A_i\Bigr)\quad\text{for all }n\ge2,
$$

and continuous along monotone sequences of events. Let $\bar\nu(A)=1-\nu(A^{c})$ be the conjugate capacity. Let $(X_n)$ be uniformly bounded random variables that are independent and identically distributed relative to $\nu$ in the sense of the paper.

**Theorem (Maccheroni and Marinacci 2005).** With Choquet integrals,

$$
\nu\Bigl(\Bigl\{\omega:\int X_1\,d\nu\le\liminf_{n\to\infty}\frac{1}{n}\sum_{i=1}^{n}X_i(\omega)\le\limsup_{n\to\infty}\frac{1}{n}\sum_{i=1}^{n}X_i(\omega)\le\int X_1\,d\bar\nu\Bigr\}\Bigr)=1.
$$

When $\nu$ is a probability measure both bounds equal the mean and this is the classical strong law.

## Expansion

- Represent the totally monotone capacity as the lower envelope of its core and relate Choquet integrals to minimal and maximal expectations.
- Reduce to indicator events of the form $\{X_i\ge t\}$ using independence relative to $\nu$.
- Under continuity of $\nu$, use summable deviation bounds along a suitable subsequence and Borel–Cantelli, and interpolate between its members by boundedness, to control both tails.

## Depends on

- [Schmeidler integral representation without additivity](schmeidler-integral-representation.md)

## Proof depends on

- [Schmeidler integral representation without additivity](schmeidler-integral-representation.md)

## Sources

- [Maccheroni and Marinacci (2005), A strong law of large numbers for capacities, Annals of Probability 33](https://doi.org/10.1214/009117904000001062)
- [Marinacci (1999), Limit Laws for Non-additive Probabilities and Their Frequentist Interpretation, Journal of Economic Theory 84](https://doi.org/10.1006/jeth.1998.2479)
