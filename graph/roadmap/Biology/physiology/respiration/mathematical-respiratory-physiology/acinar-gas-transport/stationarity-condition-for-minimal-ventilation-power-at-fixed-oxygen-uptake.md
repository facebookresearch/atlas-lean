# Stationarity condition for minimal ventilation power at fixed oxygen uptake

For sinusoidal ventilation with tracheal velocity $u_0(t) = A \sin(2\pi t/T)$, amplitude $A > 0$ and period $T > 0$, tracheal
area $S_0 > 0$, airway resistance $R > 0$ and compliance $C > 0$, let the mechanical power of breathing be

$$\mathcal P(A, T) = \frac{A^2 S_0^2\, T}{2\pi^2 C}\Bigl(1 + \frac{\pi^2 R C}{T}\Bigr),$$

the sum of the source's elastic power $A^2 S_0^2 T/(2\pi^2 C)$, with passive expiration, and its viscous power
$R A^2 S_0^2/2$. Let $A(T) > 0$ be a
given differentiable function of the period on an open interval $(a, b)$ with $a \ge 0$ (vacuously when $b \le a$) (in the source, the amplitude at which the oxygen flow
computed with its transport model, compare the
[per-branch transport equations](per-branch-transport-equations-of-oxygen-and-carbon-dioxide-in-a-symmetric-lung-tree.md),
equals a prescribed value). Then

$$\frac{d}{dT}\,\mathcal P\bigl(A(T), T\bigr) = A(T)\, R\, S_0^2\; G(T), \qquad G(T) = A'(T)\Bigl(1 + \frac{T}{\pi^2 R C}\Bigr) + \frac{A(T)}{2\pi^2 R C},$$

so the constrained critical periods are the zeros of $G$, and they depend on $R$ and $C$ only through the product $RC$.

## Remarks

The source's version: in Noël and Mauroy (2019), Section 2.6, $A(T)$ is the amplitude fixed by the oxygen-flow constraint $f_{O_2}(A, T) = F$, computed numerically from their transport model, and they state the derivative formula, the search for zeros of $G$ and the dependence on $RC$ only for that function. The statement here takes instead any positive amplitude function differentiable on an open interval of positive periods.

## Sources

- F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model of the Human Lung", *Frontiers in Physiology* 10 (2019), 488, <https://doi.org/10.3389/fphys.2019.00488>; published version (open access; PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC6498951/>), Section 2.6 (viscous and elastic powers, Equation (5) for the total power, the constraint $f_{O_2}(A, T) = F$ giving $T \mapsto A(T)$, the derivative $\partial\mathcal P/\partial T$, the function $G$, and the remark that only $RC$ matters). The source's integral expression for the viscous power is printed over half a cycle; the page does not adopt that printed form and uses the value $R A^2 S_0^2/2$ that Equation (5), the derivative and $G$ use. The source computes $A(T)$ numerically; its existence and differentiability are hypotheses of the statement.
