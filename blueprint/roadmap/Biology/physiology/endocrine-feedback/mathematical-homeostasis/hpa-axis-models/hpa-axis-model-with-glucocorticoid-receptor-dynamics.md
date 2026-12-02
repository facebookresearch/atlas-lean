# HPA axis model with glucocorticoid receptor dynamics

This four-variable model of the hypothalamic–pituitary–adrenal axis adds to the CRH → ACTH → cortisol cascade the pituitary glucocorticoid receptor, whose synthesis is up-regulated by cortisol-bound receptor dimers and which mediates cortisol's inhibition of ACTH production.

**Definition.** Let $C,A,O,R\ge0$ be the concentrations of CRH, ACTH, cortisol and pituitary glucocorticoid receptor at time $T$, with non-negative initial data (taken here), and $F\ge0$ an external stress. With positive rate constants $K_c,K_a,K_o,K_r,K_{cr}$ (production), $K_{cd},K_{ad},K_{od},K_{rd}$ (degradation), inhibition constants $K_{i1},K_{i2}>0$ and dimer affinity $K>0$, the model is

$$\frac{dC}{dT}=\frac{K_c+F}{1+O/K_{i1}}-K_{cd}C,\qquad \frac{dA}{dT}=\frac{K_aC}{1+OR/K_{i2}}-K_{ad}A,$$

$$\frac{dR}{dT}=\frac{K_r\,(OR)^2}{K+(OR)^2}+K_{cr}-K_{rd}R,\qquad \frac{dO}{dT}=K_oA-K_{od}O .$$

Cortisol–receptor binding and receptor dimerization are taken to be fast and in quasi-equilibrium, and their effect enters through the product $OR$. With $t=K_{od}T$, $c=K_{od}C/K_c$, $a=K_{od}^2A/(K_cK_a)$, $o=K_{od}^3O/(K_cK_aK_o)$, $r=K_{od}R/K_r$ and the rescaled constants $k_{cd}=K_{cd}/K_{od}$, $k_{ad}=K_{ad}/K_{od}$, $k_{rd}=K_{rd}/K_{od}$, the source writes the model as follows, with constants $f$, $k_{i1}$, $k_{i2}$, $k$, $k_{cr}$ for the rescaled stress, inhibition, affinity and basal-production constants (their expressions in the original constants are not given in the source):

$$\frac{dc}{dt}=\frac{1+f}{1+o/k_{i1}}-k_{cd}c,\qquad \frac{da}{dt}=\frac{c}{1+or/k_{i2}}-k_{ad}a,$$

$$\frac{dr}{dt}=\frac{(or)^2}{k+(or)^2}+k_{cr}-k_{rd}r,\qquad \frac{do}{dt}=a-o .$$

## Context

The source writes the hypothalamic and pituitary inhibition in the hyperbolic form, for example $(K_c+F)/(1+O/K_{i1})$, which approximates the linear form $(K_c+F)(1-O/K_{i1})$ for small $O/K_{i1}$, and notes that this form also guarantees positive ACTH concentrations. The source reports, from its computations, that the rescaled system has one or three positive steady states depending on the parameters (as $k_{rd}$ decreases, a stable and an unstable state appear beside the first), because of the cooperative receptor term, and interprets a high-receptor, low-cortisol state as a dysregulated axis; these are numerical findings for its parameter values, not theorems about every parameter set.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The receptor production term is a [Hill response](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) of $OR$ with coefficient $2$ and $K$ equal to the square of its half-saturation constant, written out so that the page needs no convention for it.

## Sources

- S. Gupta, E. Aslakson, B. M. Gurbaxani and S. D. Vernon, "Inclusion of the glucocorticoid receptor in a hypothalamic pituitary adrenal axis model reveals bistability", *Theoretical Biology and Medical Modelling* 4(1) (2007) 8, <https://doi.org/10.1186/1742-4682-4-8>; open-access published version: Model, Eq (1) (the linear-inhibition form) and Eqs (2)–(4) (the model without the receptor), Eqs (5)–(8), the quasi-equilibrium assumptions for receptor binding and dimerization, the scaled variables and Eqs (9)–(12); Steady States (one or three positive steady states).
