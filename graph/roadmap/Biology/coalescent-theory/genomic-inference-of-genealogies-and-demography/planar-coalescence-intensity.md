# First-order pairwise coalescence intensity under planar diffusion

For a dispersal rate
$\sigma$, a sample distance $r$, an effective density $D_e(t)$ at each time $t$ and a time $t$
(in generations), this is the real number

$$\psi(t) = \frac{1}{2 D_e(t)} \cdot \frac{1}{4 \pi \sigma^2 t}
  \exp\left(-\frac{r^2}{4 \sigma^2 t}\right),$$

defined for all real arguments with Lean's convention $1/0 = 0$.

`pairwise_coalescence_planar_diffusion` reads it as a coalescence intensity under these
hypotheses: $\sigma > 0$, $t > 0$ and $D_e(t) > 0$; the positions of the two lineages at each
time $t > 0$ are independent, with the planar Gaussian laws $N(x_0, \sigma^2 t I_2)$ and
$N(y_0, \sigma^2 t I_2)$, where $\|x_0 - y_0\| = r$; and the coalescence kernels are nonnegative
Lebesgue-integrable functions of total mass $1/(2 D_e(t))$ that vanish outside a closed disc about
the origin whose radius tends to $0$. Then $\psi(t)$ is the limit of the first-order coalescence
rates, the expected kernel values at the separation of the two lineages.
