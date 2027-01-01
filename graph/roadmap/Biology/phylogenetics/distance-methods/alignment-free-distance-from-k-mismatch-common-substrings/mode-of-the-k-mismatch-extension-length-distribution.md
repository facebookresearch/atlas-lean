# Mode of the k-mismatch extension length distribution

**Model.** Two DNA sequences $S_1, S_2$ of length $L$ evolve without indels from a common
ancestor. Fix a position $i$ of $S_1$. Ignore edge effects: for each of the $L$ candidate starts
$j$ in $S_2$ there is a comparison at every offset $n \ge 0$. Model the matches between positions
$i+n$ and $j+n$ by mutually independent Bernoulli indicators, with match probability $p$ if $j=i$
and $q$ otherwise, where $0 \le p < 1$ and $0 \le q < 1$. The target is $p$, from which the number of
substitutions per site follows by the Jukes-Cantor correction.

**Extensions.** For each $j$ count the consecutive matches before the first mismatch. From these
lengths choose a start $j^*$ attaining their maximum $X_i$, breaking ties against $i$. The length
of a run with no mismatch is set to zero on that null event. Skip the mismatch at offset $X_i$.
For an integer $k \ge 0$, the gap-free extension starting at offset $X_i+1$ has length
$\hat X_i(k)=m$ if its first $m$ comparisons contain exactly $k$ mismatches and the next is a
mismatch.

**Distribution.** Morgenstern, Schöbel and Leimeister give the homologous selection probability

$$w=P(j^*=i)=\sum_{n=0}^{\infty}(1-q^n)^{L-1}p^n(1-p).$$

Take $0^0=1$, including when $L=1$. For each integer $m\ge k$ they give the mixture

$$P(\hat X_i(k)=m)=w H_p(m)+(1-w)H_q(m),\qquad H_r(m)=\binom{m}{k}r^{m-k}(1-r)^{k+1}.$$

Here $H_r(m)$ is the [negative binomial mass](../../../../Probability/distributions/discrete/geometric-distribution/neg-binomial-trials-pmf.md)
for $m+1$ trials up to and including mismatch number $k+1$, with mismatch probability $1-r$.

**Modes.** For $r=p,q$, the component $H_r$ is nondecreasing from $k$ to a mode in
$[k/(1-r)-1,k/(1-r)]$ and nonincreasing thereafter. Write $m_H=k/(1-p)-1$ and
$m_B=k/(1-q)-1$ for the respective left endpoints. For $m\ge k$,

$$H_p(m+1)=\frac{(m+1)p}{m+1-k}H_p(m).$$

The comparison includes the zero tail at $p=0$:

$$H_p(m)\le H_p(m+1)\iff\frac{m+1-k}{m+1}\le p\ \text{or}\ (p=0\ \text{and}\ m>k).$$

**Estimator.** Any mode $m_{\max}\ge k$ of the homologous component gives the interval

$$\frac{m_{\max}-k}{m_{\max}}\le p\le\frac{m_{\max}+1-k}{m_{\max}+1}.$$

The lower endpoint is taken as zero when $m_{\max}=k=0$. The pair consisting of $p$ and its
[Jukes–Cantor correction](../../substitution-models/jukes-cantor-model/jc-distance.md) lies on
the curve $r\mapsto(r,d_{JC}(1-r))$ over this interval. The correction uses $\log 0=0$ and
$\log x=\log|x|$ for $x<0$; it represents a distance only for $r>1/4$ here.
The empirical rule substitutes the second peak $m_E$ of the smoothed length histogram into the
upper endpoint, giving $\hat p\approx(m_E+1-k)/(m_E+1)$; the bound is for a population component mode,
not for the empirical peak.

## Remarks

The source's claims beyond the statement above.

For realistic genome lengths
$P(j^* = i) \ll P(j^* \ne i)$, so moment estimators built on the average match length are swamped by
background matches. Because $p > q$, choosing $k$ large separates $m_H$ from $m_B$, and the location of
the homologous peak, unlike its height, does not depend on the unknown mixing weight. The estimate is
then insensitive to the background fraction and works on real sequences with indels.

## Sources

- B. Morgenstern, S. Schöbel, C.-A. Leimeister, "Phylogeny reconstruction based on the length
  distribution of k-mismatch common substrings", Algorithms for Molecular Biology 12 (2017),
  Theorem 2 and Eqs. 16-19, <https://doi.org/10.1186/s13015-017-0118-8> (PMC5724348).
