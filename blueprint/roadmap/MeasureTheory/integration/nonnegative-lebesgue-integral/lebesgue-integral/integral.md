# Bochner integral

Let $\mu$ be a measure on a set $\alpha$ with a σ-algebra, and let $G$ be a real normed vector space. The *Bochner
integral* $\int f \, d\mu$ of a function $f \colon \alpha \to G$ is $0$ unless $G$ is complete and $f$ is integrable
for $\mu$, that is, almost everywhere strongly measurable with a finite lower Lebesgue integral of $\lVert f \rVert$.
In that case it is the value, at the almost-everywhere class of $f$ in $L^1(\mu; G)$, of the continuous linear map
$L^1(\mu; G) \to G$ that extends the integral of integrable simple functions $s$,

$$\int s \, d\mu = \sum_{y \in s(\alpha)} \mu\big(s^{-1}(y)\big) \, y,$$

where $\mu(s^{-1}(y))$ is finite for every $y \ne 0$ and the term for $y = 0$ is $0$.
