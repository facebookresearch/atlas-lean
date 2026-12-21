# First two moments of a randomly restricted Fourier coefficient

Let $f$ give real
values on $n$ input signs. Independently at each position, leave the input free with
probability $\delta\in[0,1]$, otherwise fix it to either sign with equal probability.
Regard the restricted function as a table on all $n$ bits, ignoring the fixed positions.
For a frequency $S$ its mean coefficient is $\delta^{|S|}\widehat f(S)$. Its mean squared
coefficient is the sum of $\delta^{|S|}(1-\delta)^{|U\setminus S|}\widehat f(U)^2$ over
supersets $U$ of $S$. A Fourier coefficient is the uniform mean of the table multiplied
by the product of signs at the frequency's positions.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §4.3, Proposition 4.17, pp. 98–99.
