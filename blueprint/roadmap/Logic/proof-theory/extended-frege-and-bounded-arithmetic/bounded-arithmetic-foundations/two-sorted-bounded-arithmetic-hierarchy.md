# Two-sorted bounded arithmetic hierarchy V^0 through V^1

Cook and Nguyen's two-sorted theories for small circuit and space complexity classes satisfy the ascending chain $V^0 \subsetneq VTC^0 \subseteq VNC^1 \subseteq VL \subseteq VNL \subseteq V^1$, where each theory corresponds via $\Sigma^B_1$-definability to its respective function class.

Consider the two-sorted theories over $\mathcal{L}^2_A$ defined by Cook and Nguyen: $V^0$ (for $\mathrm{AC}^0$), $VTC^0$ (for $\mathrm{TC}^0$, adding $\mathrm{NUMONES}$), $VNC^1$ (for $\mathrm{NC}^1$, adding monotone formula evaluation $\mathrm{MFV}$), $VL$ (for $\mathrm{L}$), $VNL$ (for $\mathrm{NL}$, equivalently $V^1\text{-}\mathrm{KROM}$), and $V^1$ (for $\mathrm{P}$, adding $\Sigma^B_1\text{-}\mathrm{COMP}$).

**Theorem (Cook–Nguyen).** The theories satisfy the chain of inclusions

$$
V^0 \subsetneq VTC^0 \subseteq VNC^1 \subseteq VL \subseteq VNL \subseteq V^1,
$$

where the first inclusion $V^0 \subsetneq VTC^0$ is strict (since $VTC^0$ proves $\mathrm{NUMONES}$, while $V^0$ cannot witness majority in $\mathrm{FAC}^0$). Each theory $VC$ in the chain has $\Sigma^B_1$-definable functions equal to the corresponding uniform function class $\mathrm{FC}$.

**Proof sketch.** Every axiom of $VTC^0$ ($\mathrm{NUMONES}$) is provable in $VNC^1$ via carry-save binary summation encoded as monotone balanced formulas evaluated by $\mathrm{MFV}$ (Cook–Nguyen, Section IX.5.4). Logspace evaluation of balanced formulas places $VNC^1 \subseteq VL$, deterministic reachability embeds in directed reachability giving $VL \subseteq VNL$, and $\Sigma^B_1$-comprehension / polynomial-time evaluation in $V^1$ proves the defining axioms of $VNL$. Strictness of $V^0 \subsetneq VTC^0$ follows from Furst–Saxe–Sipser / Ajtai showing $\mathrm{MAJ} \notin \mathrm{AC}^0$ combined with the witnessing theorem for $V^0$.

## Depends on

- [The two-sorted theories V^0 and VNC^1](../bounded-arithmetic-correspondences/two-sorted-theories-v0-and-vnc1.md)
- [Cook–Nguyen two-sorted theory VTC^0](two-sorted-theory-vtc0.md)
- [Cook–Nguyen two-sorted theory V^1](two-sorted-theory-v1.md)

## Proof depends on

- [Definable functions of V^0 and VTC^0 characterize FAC^0 and FTC^0](vtc0-characterizes-ftc0.md)
- [Witnessing theorem for V^1 and characterization of FP](v1-characterizes-fp.md)

## Sources

- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter IX, Sections IX.2–IX.6, especially Section IX.5.4 proving $VTC^0 \subseteq VNC^1$ and Chapter VI for $V^1$).
- S. A. Cook and L. Fontes, "Formal theories for linear algebra", *Logical Methods in Computer Science* 8(1):25, 2012, [doi:10.2168/LMCS-8(1:25)2012](https://doi.org/10.2168/LMCS-8(1:25)2012) (Section 1, Equation (1.4): the chain $V^0 \subset V^0(2) \subset VTC^0 \subseteq VNC^1 \subseteq VL \subseteq VNL \subseteq VP$).
