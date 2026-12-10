
# Hiring and employment probabilities in a large urn-ball market

In a large labor market with directed search, a recruiting firm that attracts an expected number $a \ge 0$ of applicants, its *queue length*, hires with probability

$$h(a) = 1 - e^{-a},$$

the probability that at least one applicant arrives when the number of applicants is Poisson with mean $a$. Each applicant is hired with probability

$$q(a) = \frac{1 - e^{-a}}{a} \quad (a > 0), \qquad q(0) = 1,$$

the expected number hired, $h(a)$, divided by the expected number of applicants. For the analysis of a firm's offer write

$$f(a) = q(a)\,\bigl(e^{a} - 1 - a\bigr).$$

Given a vacancy cost $C > 0$ and an application cost $S > 0$, the *maximal queue length* $\bar a$ is positive and satisfies $e^{\bar a} - 1 - \bar a = C/S$.

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 2.2, equations (3)–(5), and Section 3.3, equation (13), for $h$ and $q$; Section 4.1, equations (20) and (21), for $f$ and $\bar a$. The source derives $h$ as the limit of a finite market with $L \to \infty$ workers; this page states the limiting functions; $q(0) = 1$ is this page's convention.
