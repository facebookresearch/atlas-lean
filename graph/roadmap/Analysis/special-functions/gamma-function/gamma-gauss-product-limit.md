# Euler's limit for the gamma function

Let $\Gamma$ be the gamma function on $\mathbb{C}$, taken to be $0$ at its poles $0,-1,-2,\dots$. For a complex number $s$ and a natural number $n$ put

$$G_n(s)=\frac{n^{s}\,n!}{\prod_{j=0}^{n}(s+j)},$$

with $n^{s}$ the principal complex power, so $0^{s}=0$ unless $s=0$, and with the quotient read as $0$ whenever the product in the denominator vanishes. Then for **every** complex $s$, including the poles,

$$G_n(s)\longrightarrow\Gamma(s)\qquad(n\to\infty).$$

At $s=-m$ with $m$ a natural number the factor $s+m$ makes the denominator vanish for every $n\ge m$, so $G_n(s)$ is eventually $0$ there, which is also the value of $\Gamma$ at that pole; the statement therefore needs no hypothesis on $s$.

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, Version 1.2.8 of 2026-09-15,
  <https://dlmf.nist.gov/5.8>, equation 5.8.1, Euler's limit for $\Gamma$, there stated for $s$ away from the poles.
