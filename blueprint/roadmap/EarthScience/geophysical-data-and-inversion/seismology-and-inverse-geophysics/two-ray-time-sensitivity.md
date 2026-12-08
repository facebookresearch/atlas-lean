# Two nearly redundant travel-time observations

A second ray may make a two-cell model unique without making either cell easy to measure. The useful signal is the **difference** of the two travel times: the part common to both rays cancels.

Take positive real cell slownesses $s_1,s_2$ and two fixed rays of the same phase. Write all lengths as numerical values in km, slownesses in s/km and times in seconds. The rows of the ray-length matrix $A$ are $(1,1)$ and $(1,1+\varepsilon)$, where $\varepsilon>0$ is the extra length in cell 2 in these units. For the exact times $t=As$ the unique solution is

$$
s_2=\frac{t_2-t_1}{\varepsilon},\qquad s_1=t_1-s_2.
$$

With $A$ and $t_1$ fixed, changing $t_2$ to $t_2+\delta$ changes the recovered $(s_1,s_2)$ by exactly $(-\delta/\varepsilon,\delta/\varepsilon)$. This perturbed real solution is positive in both cells exactly when $-\varepsilon s_2<\delta<\varepsilon s_1$.

## Start with two identical rows

First let both rays spend 1 km in each cell. Take $(s_1,s_2)=(1/2,1/4)$ or $(5/8,1/8)$ s/km. Both pairs are positive, yet both give the same table: $(3/4,3/4)$ s. The second row repeats the first sum. These are two members of the [positive single-row family](../null-space-in-travel-time-tomography/single-row-positive-ambiguity.md); recording that sum twice does not distinguish them. Both rays cross **both** cells. What is missing is the contrast between the cells, not coverage of either cell in isolation.

## Change one length and solve

Now let the second ray spend $1+\varepsilon$ km in cell 2. Subtracting $t_1=s_1+s_2$ from $t_2=s_1+(1+\varepsilon)s_2$ leaves $t_2-t_1=\varepsilon s_2$. Since $\varepsilon$ is nonzero this forces $s_2$, and the first row then forces $s_1$. Substitution recovers both times. The same subtraction with $t_2+\delta$ adds $\delta/\varepsilon$ to $s_2$; $s_1$ must lose the same amount to keep the first sum fixed. Requiring both updated values to exceed zero gives the strict bounds above. An incompatible table has no positive exact fit, even though it has a unique real solution.

## Read the size of the error

Use $(1/2,1/4)$ s/km and keep the first pick at $0.7500$ s. In each case make only the second pick $0.0010$ s late. Each row below describes a separate choice of the **second ray**, not a third observation.

| Extra path in cell 2 (km) | Exact second time (s) | Late second time (s) | Recovered $(s_1,s_2)$ (s/km) |
| ---: | ---: | ---: | ---: |
| $1$ | $1.0000$ | $1.0010$ | $(0.499,0.251)$ |
| $0.01$ | $0.7525$ | $0.7535$ | $(0.400,0.350)$ |

The first line starts from the [full-rank two-cell example](../null-space-in-travel-time-tomography/inversion-recovers-slowness.md). In the second, the two exact times differ by only $0.0025$ s. A $0.0010$ s error is 40% of that difference and therefore 40% of the true second slowness. Both recovered pairs fit their **respective late tables exactly**. A zero residual is not an error bar.

For each positive $\varepsilon$ the inverse exists on real pairs, but its response to a second-pick error grows like $1/\varepsilon$ as the two length rows approach each other. At $\varepsilon=0$ the division is invalid and the ambiguity is exact, even with noiseless picks. The factor $1/\varepsilon$ is an **absolute, directional** gain here, not a dimensionless matrix condition number. If both times shift by the same amount their difference is unchanged and so is the inferred $s_2$. For the general relative, norm-based comparison see [Condition number bound, right-hand side perturbed only](../../../LinearAlgebra/matrix-decompositions/perturbation-theory-for-linear-systems/condition-number-bound/norm-sub-div-norm-le-of-rhs.md).

## Depends on

- [Travel times from a matrix of ray lengths](../null-space-in-travel-time-tomography/travel-time-same-iff-nullspace.md).

## Proof depends on

- [Travel times from a matrix of ray lengths](../null-space-in-travel-time-tomography/travel-time-same-iff-nullspace.md).

## Sources

- KAUST, [*Straight Ray Tomography Example*](https://csim.kaust.edu.sa/files/SeismicInversion/Chapter.Tomo/lab.tomo1/lab1.html), Objective and Background, gives the fixed-ray system $Ls=t$ and explains that it excludes ray bending. [Geophysics for Practicing Geoscientists, “Travel times”](https://gpg.geosci.xyz/content/seismic/traveltimes.html), opening equation and “Refracted ray in a two layered-earth,” adds the segment times, each length divided by its layer speed. Applying that sum to our two prescribed rays gives the displayed rows.
- T. Driscoll and R. Braun, [*Fundamentals of Numerical Computation*, §2.8, “Conditioning of linear systems”](https://tobydriscoll.net/fnc-julia/linsys/condition-number.html), derivation before Definition 2.8.1: a fixed invertible matrix maps a solution increment to the right-hand-side increment. Taking that increment to be $(0,\delta)$ gives the exact component errors above; Definition 2.8.1 instead measures worst-case relative amplification in a chosen norm.
