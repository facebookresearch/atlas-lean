# The continuous existential in the PCF model

In Plotkin's standard model the ground domains are $D_\iota=\{\bot,0,1,\ldots\}$ and
$D_o=\{\bot,\mathit{tt},\mathit{ff}\}$. In each, $\bot$ is least and distinct elements
other than $\bot$ are incomparable. A function type denotes the space of all continuous
maps between the corresponding domains, ordered pointwise. Continuity means preservation
of suprema of directed sets, where a directed set is nonempty and contains an upper bound
for each pair of its elements.

The **continuous existential** $\exists\in D_{(\iota\to o)\to o}$ takes any continuous
predicate $f:D_\iota\to D_o$ to the following truth value:

$$
\exists(f)=
\begin{cases}
\mathit{ff} & \text{if } f(\bot)=\mathit{ff},\\
\mathit{tt} & \text{if } f(n)=\mathit{tt}\text{ for some }n\in\{0,1,2,\ldots\},\\
\bot & \text{otherwise}.
\end{cases}
$$

## Depends on

- [PCF with the parallel conditional](pcf-with-the-parallel-conditional.md)

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>: Section 2, pages 227–228 (continuity, function spaces and Figures 1 and 2); Section 5, page 250, first display (the functional and its three cases).
