# Stem cell division model

Clayton–Klein–Simons stem-cell division model: construction and the critical case. Each cell has
an exponential rate-`λ` lifetime independent of its outcome and all other cells: two stem daughters
with probability `rPlus`, one stem and one committed daughter with probability
$1-\mathit{rPlus}-\mathit{rMinus}$, or two committed daughters with probability `rMinus`. The
generation construction gives the stem count, including asymmetric divisions that leave its value
unchanged; the count starts at `N₀`, zero is absorbing, and each count is measurable. Under
homeostatic balance $\mathit{rPlus} = \mathit{rMinus} = r > 0$ the stem count is the critical linear
birth–death process with birth and death rates $r \cdot \lambda \cdot n$: its law at each time is
that process's transition law from `N₀`, and given its history up to time `s`, its law at time
$s + t$ is the transition law from its value at `s`.

## Sources

- A. M. Klein and B. D. Simons, "Universal patterns of stem cell fate in cycling adult tissues", Development 138(15) (2011), 3103–3111, Box 2 ("Cell-autonomous self-renewal"), https://doi.org/10.1242/dev.060103, for the balanced case as a critical birth–death process; E. Clayton et al., "A single type of progenitor cell maintains normal epidermis", Nature 446 (2007), 185–189, Supplementary Information, eq. (5), https://doi.org/10.1038/nature05574, for the division model with fate probabilities $r$, $1-2r$ and $r$. Unequal fate probabilities, and the truncation, starting-value, absorption and measurability clauses, are this formalization's.
