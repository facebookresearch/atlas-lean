# Explicit inverse of the symmetric Butler–Volmer relation

Fix the exchange current density $j_0>0$, a positive integer electron count $n$,
absolute temperature $T>0$, Faraday constant $F>0$ and gas constant $R>0$.
Set $f=F/(RT)$ and take equal, fixed transfer coefficients $\alpha_a=\alpha_c=\alpha>0$.
For every real activation overpotential $\eta$, the oxidation-positive
[Butler–Volmer current density](butler-volmer-equation.md) is

$$
j(\eta)=j_0\bigl(e^{\alpha n f\eta}-e^{-\alpha n f\eta}\bigr)
       =2j_0\sinh(\alpha n f\eta).
$$

For every real current density $J$, put

$$
g(J)=\frac{1}{\alpha n f}\operatorname{arsinh}\!\left(\frac{J}{2j_0}\right)
    =\frac{1}{\alpha n f}\ln\!\left(\frac{J}{2j_0}+\sqrt{1+\frac{J^2}{4j_0^2}}\right).
$$

These functions are two-sided inverses: $j(g(J))=J$ for every $J\in\mathbb R$
and $g(j(\eta))=\eta$ for every $\eta\in\mathbb R$.
In particular, when $\alpha=1/2$,

$$
j(\eta)=2j_0\sinh\!\left(\frac{nF\eta}{2RT}\right),\qquad
g(J)=\frac{2RT}{nF}\operatorname{arsinh}\!\left(\frac{J}{2j_0}\right).
$$

## Context

The [general inverse theorem](inverse-of-the-butler-volmer-relation.md) does not require symmetry.

## Depends on

- [Butler–Volmer equation](butler-volmer-equation.md)
- [Real hyperbolic sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-hyperbolic-sine.md)
- [Real inverse hyperbolic sine](../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/arsinh.md)

## Proof depends on

- [The real hyperbolic sine and its inverse](../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/sinh-equiv.md)

## Sources

- C. Lim and M. Z. Bazant, [*10.626 Electrochemical Energy Systems*, Lecture 13: Butler-Volmer equation](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/56cfa6e0f28bc8fc1a647cbe679384d1_MIT10_626S14_S11lec13.pdf#page=4), MIT OpenCourseWare (2011 notes, Spring 2014 course), §2, p. 2 and §3C, p. 4, the two displayed equations above Fig. 2. The displays use total currents and $\alpha=1/2$. The arbitrary positive common coefficient and logarithmic expression are consequences of the stipulated law and the hyperbolic identities, not claims about the lecture's parameter range.
- ATLAS, [Butler–Volmer electrode kinetics](https://github.com/facebookresearch/atlas-lean/blob/2c163d1726640a0c4d5b9d63562abacdad0382d8/library/Domains/Chemistry/Kinetics/ButlerVolmer.lean#L178-L183), `netCurrentDensity_symmetric`: the forward identity for equal coefficients.
- Mathlib, [*Inverse of the sinh function*](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Arsinh.lean#L52-L105), `Real.arsinh`, `Real.sinh_arsinh` and `Real.arsinh_sinh`: the logarithmic definition and both inverse identities before scaling.
