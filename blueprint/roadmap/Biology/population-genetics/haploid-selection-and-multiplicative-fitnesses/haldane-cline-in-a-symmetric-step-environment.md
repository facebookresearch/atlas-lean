# Haldane's cline in a symmetric step environment

Let $s > 0$ and $m > 0$. On the line, let selection on an allele $A$ follow the symmetric step pattern
$s(x) = s$ for $x > 0$ and $s(x) = -s$ for $x < 0$, and let $m$ be the variance of the displacement under migration.
A cline is a function $p : \mathbb R \to (0, 1)$, the frequency of $A$ at position $x$, that satisfies

$$\frac m2\,\frac{d^2p}{dx^2} + s(x)\,p(1 - p) = 0$$

on $x < 0$ and on $x > 0$, with $p$ and $dp/dx$ continuous at $x = 0$, $p(x) \to 0$ and $dp/dx \to 0$ as
$x \to -\infty$, and $p(x) \to 1$ and $dp/dx \to 0$ as $x \to \infty$. Then the function $p$ with $p(0) = \frac12$,

$$p(x) = -\frac12 + \frac32\tanh^2\Bigl(\sqrt{s/2m}\,x + \tanh^{-1}\sqrt{2/3}\Bigr) \qquad (x > 0)$$

and $p(x) = 1 - p(-x)$ for $x < 0$ is a cline, and its slope at the center is

$$\frac{dp}{dx}(0) = \Bigl(\frac{s}{3m}\Bigr)^{1/2}.$$

## Proof sketch

Derived here; Felsenstein states the formula for $x > 0$ without derivation and the slope at the center with the
derivation recalled under Remarks. For $x > 0$ put $u = \sqrt{s/2m}\,x + \tanh^{-1}\sqrt{2/3}$ and $T = \tanh u$. Then
$dp/dx = 3\sqrt{s/2m}\,T(1 - T^2)$ and $d^2p/dx^2 = \frac{3s}{2m}(1 - T^2)(1 - 3T^2)$, while
$p(1 - p) = \frac34(3T^2 - 1)(1 - T^2)$, so $\frac m2\,d^2p/dx^2 = -s\,p(1 - p)$. Since $u$ increases from
$\tanh^{-1}\sqrt{2/3}$ to $\infty$, $\frac23 < T^2 < 1$, so $\frac12 < p < 1$; as $x \to 0^+$, $p \to \frac12$ and
$dp/dx \to 3\sqrt{2/3}\cdot\frac13\sqrt{s/2m} = (s/3m)^{1/2}$; and as $x \to \infty$, $p \to 1$ and $dp/dx \to 0$.
For $x < 0$, $p(x) = 1 - p(-x)$ has $dp/dx(x) = dp/dx(-x)$ and $d^2p/dx^2(x) = -d^2p/dx^2(-x)$, while
$s(x) = -s(-x)$ and $p(1 - p)$ takes the same value at $x$ and $-x$, so the equation holds on $x < 0$, with
$0 < p < \frac12$; $p$ and $dp/dx$ are continuous at $0$, and $p \to 0$ and $dp/dx \to 0$ as $x \to -\infty$.

## Remarks

Felsenstein obtains the equation, his (IV-61), for a continuum of populations with discrete generations, haploid (or
geometrically intermediate diploid) selection with coefficient $s(x)$ favoring $A$, and migration whose displacement
has mean $0$ and variance $m$, by ignoring terms in $m^2$, in $s^2(x)$ and in the product $m\,s(x)$ ((IV-56)–(IV-61),
pp. 204–205). He attributes the solution for a step pattern with symmetric selection to Haldane (1948), gives it for
$x > 0$ as (IV-63), with $\tanh^{-1}(\sqrt{2/3}) = 1.1462158$, and says that for $x < 0$ there is a corresponding
formula with the same slope, reflected so that $p(-x) = 1 - p(x)$ (pp. 205–206).

For the slope, Felsenstein writes the equation on the right half as $d^2p/dx^2 = -\frac{2s}{m}p(1 - p)$, (IV-64), puts
$y = dp/dx$ and $a = 2s/m$, and separates the variables, $y\,dy = -a\,p(1 - p)\,dp$, (IV-65)–(IV-68). Integrating
gives $\frac{y^2}{2} + C = -\frac{ap^2}{2} + \frac{ap^3}{3}$, (IV-69), and requiring that the slope $y$ be $0$ "at"
$p = 1$ gives $C = -a/6$ and $y = \bigl[\frac a3 - ap^2 + \frac{2a}{3}p^3\bigr]^{1/2}$, (IV-70). The solution of
interest runs through $p = \frac12$ at $x = 0$, "which is not to say that there might not be other solutions as well",
and substituting $p = \frac12$ gives the slope $(s/3m)^{1/2}$ in the center of the cline, (IV-71); the slope depends
on $s$ and $m$ only through their ratio (pp. 206–207).

The conditions that define a cline are Haldane's: the frequency $y$ tends to $0$ as $x \to -\infty$ and to $1$ as
$x \to \infty$, has a definite value $b$ on the boundary $x = 0$, and has a derivative $dy/dx$ that is continuous at
the boundary, while $d^2y/dx^2$ changes sign abruptly there (p. 278), and $dy/dx \to 0$ as $x \to \pm\infty$ (p. 280).
Felsenstein also requires the slope to vanish as the cline approaches $p = 1$ (p. 207). Haldane takes as unit of
distance the root mean square of the distance travelled between birth and breeding in the direction normal to the
boundary (p. 278). In "Theory of a cline in the absence of interbreeding" he considers two species that migrate at
random at the same rate, $y$ the frequency of species $A$ at distance $x$ from the boundary, with relative fitness
$1 + K$ in the positive area and $1 - k$ in the negative area, $K$ and $k$ being small and positive as in his
assumption (4) (p. 278). His equations are $d^2y/dx^2 = -2Ky(1 - y)$ for $x > 0$ and $d^2y/dx^2 = 2ky(1 - y)$ for
$x < 0$, his (4), whence $(dy/dx)^2 = \frac23K(1 - 3y^2 + 2y^3)$ for $x > 0$ and $(dy/dx)^2 = \frac23k(3y^2 - 2y^3)$
for $x < 0$ (p. 282). The boundary value $b$ is given by $2b^3 - 3b^2 + K/(K + k) = 0$, his (5), and, with $m^2$ the
mean square of the migration distance, so that the root mean square in the $x$ direction is $m/\sqrt2$ (p. 281), the
cline is $\sqrt K\,x/m = \tanh^{-1}\sqrt{(1 + 2y)/3} - \tanh^{-1}\sqrt{(1 + 2b)/3}$ for $x > 0$ and
$\sqrt k\,x/m = \tanh^{-1}\sqrt{1 - 2b/3} - \tanh^{-1}\sqrt{1 - 2y/3}$ for $x < 0$, his (6) (p. 283).

Bürger considers $P'' + \lambda\alpha(x)P(1 - P)(1 + h - 2hP) = 0$ with $\alpha(x) = \alpha_+$ for $x \ge 0$ and
$\alpha(x) = -\alpha_-$ for $x < 0$, $\alpha_\pm > 0$, $\lambda = 2/\sigma^2$ with $\sigma^2$ the migration variance,
and $-1 \le h \le 1$, with $0 < P < 1$, $P(-\infty) = 0$, $P(+\infty) = 1$ and $P'(\pm\infty) = 0$, (2.7), (2.10) and
(3.1)–(3.2), and proves that it has a unique continuously differentiable solution (Theorem 3.2). He notes that $P''$
is not continuous at $0$, (3.26), and that $P(x, c\lambda) = P(\sqrt c\,x, \lambda)$, (3.25). In the absence of
dominance, $h = 0$, he writes the solution as the well-known clinal solution (Haldane 1948, Nagylaki 1976),
$P(x) = -\frac12 + \frac32\tanh^2[\frac12(X_+ + \ln A_+)]$ for $x \ge 0$ and
$P(x) = \frac32 - \frac32\tanh^2[\frac12(X_- - \ln A_-)]$ for $x < 0$, (3.29), with $X_\pm = xa_\pm$,
$a_\pm = \sqrt{\lambda\alpha_\pm}$, $\ln A_+ = 2\tanh^{-1}\sqrt{(1 + 2a_0)/3}$,
$\ln A_- = 2\tanh^{-1}\sqrt{(3 - 2a_0)/3}$ and $a_0$ the unique solution in $(0, 1)$ of
$3a_0^2 - 2a_0^3 = \alpha_+/(\alpha_+ + \alpha_-)$, (3.30), and observes that $a_0 = \frac12$ if and only if
$a_+ = a_-$ (pp. 5, 7–8 and 10–17).

## Expansion

The following are derived here, not stated in the sources.

- Multiplying the equation by $dp/dx$ and integrating with the conditions at $\pm\infty$ gives, for every cline,
  $\frac m4(dp/dx)^2 = s(\frac16 - \frac{p^2}{2} + \frac{p^3}{3}) = \frac s6(1 - p)^2(1 + 2p)$ for $x > 0$ and
  $\frac m4(dp/dx)^2 = s(\frac{p^2}{2} - \frac{p^3}{3}) = \frac s6p^2(3 - 2p)$ for $x < 0$. These are Felsenstein's
  (IV-70) on the right half and Haldane's first integrals with $K = k = s$ in units with $m = 1$.
- Every cline has $p(0) = \frac12$: continuity of $dp/dx$ at $0$ equates the two right sides at $b = p(0)$, which gives
  $4b^3 - 6b^2 + 1 = (2b - 1)(2b^2 - 2b - 1) = 0$, whose only root in $(0, 1)$ is $\frac12$, the other two being
  $(1 \pm \sqrt3)/2$. This is Haldane's (5) with $K = k$.
- The cline is unique. By the first integrals $dp/dx$ never vanishes, and it is continuous on $\mathbb R$, so it has
  one sign, which is positive since $p$ goes from $0$ to $1$. Hence $dp/dx = F(p)$ with
  $F(q) = \sqrt{2s/3m}\,(1 - q)\sqrt{1 + 2q}$ for $x > 0$, and since $F > 0$ on $(0, 1)$ and $p(0) = \frac12$,
  $x = \int_{1/2}^{p(x)} dq/F(q)$ determines $p(x)$; the same argument with $F(q) = \sqrt{2s/3m}\,q\sqrt{3 - 2q}$
  applies on $x < 0$. So the function of the statement is the only cline, and every cline satisfies
  $p(-x) = 1 - p(x)$.
- No cline is twice differentiable at $0$: by the equation and $p(0) = \frac12$, $d^2p/dx^2 \to -s/(2m)$ as
  $x \to 0^+$ and $d^2p/dx^2 \to s/(2m)$ as $x \to 0^-$.
- The cline depends on $x$ only through $x\sqrt{s/m}$, and $\tanh^{-1}\sqrt{2/3} = \ln(\sqrt3 + \sqrt2)$.
- Haldane's (6) with $K = k = s$ gives the cline of the statement: by (5), $b = \frac12$, and his $m^2$ is twice the
  variance $m$ of the statement, so that his $\sqrt K\,x/m$ is $\sqrt{s/2m}\,x$ here; solving the first line of (6)
  for $y$ gives the formula for $x > 0$, and the second line gives $p(x) = 1 - p(-x)$ for $x < 0$.
- Dividing the equation by $m/2$ gives Bürger's equation with $h = 0$ and $\lambda\alpha_\pm = 2s/m$, so that
  $a_+ = a_- = \sqrt{2s/m}$, $a_0 = \frac12$, $\ln A_+ = \ln A_- = 2\tanh^{-1}\sqrt{2/3}$ and
  $\frac12(X_+ + \ln A_+) = \sqrt{s/2m}\,x + \tanh^{-1}\sqrt{2/3}$; so (3.29) is the cline of the statement, and his
  Theorem 3.2 gives its uniqueness again. With $\lambda\alpha_+ = 2K$ and $\lambda\alpha_- = 2k$ in Haldane's units,
  (3.30b) is Haldane's (5) with $b = a_0$.

## Related topics

- [Single-locus cline with dominance in a step environment](../selection-migration-and-transmission/migration-and-selection/two-locus-clines-in-a-step-environment/single-locus-cline-with-dominance-in-a-step-environment.md)
- [Logistic trajectory of a selective sweep](../../detecting-selection/selective-sweeps-and-haplotype-scans/selective-sweeps/sweep-traj.md)

## Sources

- J. B. S. Haldane, "The theory of a cline", *J. Genetics* 48 (1948), 277–284, <https://doi.org/10.1007/BF02986626>, read in the copy in the archive of the Indian Academy of Sciences, <https://www.ias.ac.in/article/fulltext/jgen/048/03/0277-0284>: the assumptions and the conditions at the boundary and as $x \to \pm\infty$, pp. 278 and 280; $m$, p. 281; "Theory of a cline in the absence of interbreeding", (4)–(6), pp. 282–283.
- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section IV.11 "Selection-Migration Clines", "Approximate solutions of clines", pp. 204–207, (IV-56)–(IV-71).
- R. Bürger, "Two-locus clines on the real line with a step environment", *Theor. Popul. Biol.* 117 (2017), 1–22, <https://doi.org/10.1016/j.tpb.2017.08.002>: (2.7) and (2.10) in Section 2; Section 3, (3.1)–(3.2), Theorem 3.2, (3.25), (3.26) and (3.29)–(3.30), with section, theorem and equation numbers and pages as in arXiv:1708.03499v1, the version read.
