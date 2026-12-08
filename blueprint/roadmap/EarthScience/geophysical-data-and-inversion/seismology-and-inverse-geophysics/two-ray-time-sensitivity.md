# Two nearly redundant travel-time observations

A second ray may make a two-cell model unique without making either cell easy to measure. The useful signal is the **difference** of the two travel times: the part common to both rays cancels.

Take positive real cell slownesses $s_1,s_2$ and two fixed rays of the same phase. Write all lengths as numerical values in km, slownesses in s/km and times in seconds. The rows of the ray-length matrix $A$ are $(1,1)$ and $(1,1+\varepsilon)$, where $\varepsilon>0$ is the extra length in cell 2 in these units. For the exact times $t=As$ the unique solution is

$$
s_2=\frac{t_2-t_1}{\varepsilon},\qquad s_1=t_1-s_2.
$$

With $A$ and $t_1$ fixed, changing $t_2$ to $t_2+\delta$ changes the recovered $(s_1,s_2)$ by exactly $(-\delta/\varepsilon,\delta/\varepsilon)$. This perturbed real solution is positive in both cells exactly when $-\varepsilon s_2<\delta<\varepsilon s_1$.

## Expansion

Statement prerequisites:

- [Travel times from a matrix of ray lengths](../null-space-in-travel-time-tomography/travel-time-same-iff-nullspace.md).

Proof prerequisites:

- [Travel times from a matrix of ray lengths](../null-space-in-travel-time-tomography/travel-time-same-iff-nullspace.md).

## Sources

- KAUST, [*Straight Ray Tomography Example*](https://csim.kaust.edu.sa/files/SeismicInversion/Chapter.Tomo/lab.tomo1/lab1.html), Objective and Background, gives the fixed-ray system $Ls=t$ and explains that it excludes ray bending. [Geophysics for Practicing Geoscientists, “Travel times”](https://gpg.geosci.xyz/content/seismic/traveltimes.html), opening equation and “Refracted ray in a two layered-earth,” adds the segment times, each length divided by its layer speed. Applying that sum to our two prescribed rays gives the displayed rows.
- T. Driscoll and R. Braun, [*Fundamentals of Numerical Computation*, §2.8, “Conditioning of linear systems”](https://tobydriscoll.net/fnc-julia/linsys/condition-number.html), derivation before Definition 2.8.1: a fixed invertible matrix maps a solution increment to the right-hand-side increment. Taking that increment to be $(0,\delta)$ gives the exact component errors above; Definition 2.8.1 instead measures worst-case relative amplification in a chosen norm.
