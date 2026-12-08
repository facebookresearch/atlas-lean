# Quotient combiner of an independent p-value and e-value

For a null hypothesis $H$, a
p-value is a random variable $P$ with values in $[0, 1]$ that is valid under $H$,
$\Pr(P \le t) \le t$ for all $t \in [0, 1]$, and an e-value is a random variable $E$ with values in
$[0, \infty]$ and $\mathbb{E}[E] \le 1$ under $H$. Define the quotient combiner
$Q : [0, 1] \times [0, \infty] \to [0, 1]$,

$$Q(p, e) = \frac{p}{e} \wedge 1$$

(with $0/0 = 0$, $p/0 = \infty$ for $p > 0$ and $p/\infty = 0$, so $Q(0, 0) = 0$; setting
$Q(0, 0) = 1$ would make $Q$ inadmissible since replacing $Q(0, 0)$ by $0$ preserves validity
because $\Pr(P = 0) = 0$ for every valid p-value $P$). **Theorem.** If $P$ and $E$ are independent
under $H$, then $Q(P, E)$ is a valid p-value, and $Q$ is admissible in the source's class: no
function $F : [0, 1] \times [0, \infty] \to [0, 1]$ that is nondecreasing in $p$, nonincreasing in
$e$, and returns a valid p-value $F(P, E)$ for every independent valid p-value $P$ and e-value $E$
satisfies $F \le Q$ pointwise with $F(p, e) < Q(p, e)$ for some $(p, e)$.

## Sources

- N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple testing*, Biometrika (2023). <https://doi.org/10.1093/biomet/asad057> Section 3.1, Theorem 3.1 and Remark 3.2; proof in the supplement, Section S1.1(ii). Section numbering follows the authors' manuscript; the journal's numbering may differ.
