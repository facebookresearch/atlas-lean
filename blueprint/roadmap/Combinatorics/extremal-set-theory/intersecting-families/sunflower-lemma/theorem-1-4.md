# Alweiss–Lovett–Wu–Zhang sunflower bound

There is an absolute real constant $c$ with the following property. For all natural numbers
$r\ge3$ and $w\ge2$, let $X$ be a finite ground set and $\mathcal F$ a family of distinct
subsets of $X$, each of size at most $w$. If

$$|\mathcal F| \ge \bigl(c r^3 \log_{1.9} w\,\log_{1.9}(\log_{1.9} w)\bigr)^w,$$

then there is a subfamily $S\subseteq\mathcal F$ of exactly $r$ members such that any two
distinct members of $S$ intersect in $\bigcap S$. Here $\log_b x=\ln(x)/\ln(b)$ on positive
arguments; the base $1.9$ makes the iterated logarithm positive even at $w=2$.

## Sources

- Ryan Alweiss, Shachar Lovett, Kewen Wu, and Jiapeng Zhang, [*Improved bounds for the sunflower lemma*](https://arxiv.org/abs/1908.08483v3), Annals of Mathematics 194 (3), 2021, Theorem 1.4, p. 2, and the logarithm convention immediately following it. The theorem does not give a numerical coefficient.
- The [AnnalsChallenge](https://github.com/ImperialCollegeLondon/AnnalsChallenge) and lean-eval problem `annals_improved_bounds_sunflower_lemma` name the unspecified coefficient separately. Here it is quantified in the statement. For a *derived* numerical choice using a later uniform bound, see the [coefficient and its derivation](c.md).
