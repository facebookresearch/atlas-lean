# Closed passive tracer exchange between two finite reservoirs

A barrier can pass solute without transporting solvent. In a closed two-reservoir model, the *same* transfer rate removes tracer from one side and adds it to the other. Equal transfer of amount does not mean equal rates of concentration change.

Let two well-mixed reservoirs have fixed volumes $V_1,V_2>0$ and nonnegative initial concentrations of a single inert, uncharged tracer. There is no reaction, binding, inflow or outflow, and no appreciable storage in the barrier. Assume a fixed area $a>0$, the same partition coefficient at both faces, and a constant permeability $P$. For $P>0$ take the linear slab flux law; $P=0$ denotes a separate, impermeable boundary case. Define $G=aP$, in volume per time.

With positive direction from reservoir 1 to reservoir 2, the areal flux is $J=P(c_1-c_2)$, in amount per area per time. The *total* transfer rate is $aJ=G(c_1-c_2)$, in amount per time. A trajectory consists of differentiable concentrations on $t\ge0$ (right derivatives at zero) with the prescribed initial values and

$$
V_1 c_1'=-G(c_1-c_2),\qquad V_2 c_2'=G(c_1-c_2).
$$

To use the amount budget, put $N_i=V_i c_i$. Set input and elimination to zero and set the exchange rate constants to $k_{12}=G/V_1$ and $k_{21}=G/V_2$. Then $N_1+N_2$ stays fixed: for $t>0$ and $0<\varepsilon<t$, the budget applied on $[0,t-\varepsilon]$ to the amounts shifted by $\varepsilon$, which have two-sided derivatives there, gives the same total at $\varepsilon$ and at $t$; the right derivatives at zero make the total right-continuous at zero, so letting $\varepsilon\to0$ gives the same total at $0$. For $G>0$ the two rate constants coincide precisely for equal volumes; for $G=0$ they both vanish at any volumes. This model does not treat either finite reservoir as a perfect sink.

## Depends on

- [Solubility–diffusion permeability and areal flux](../../biochemistry/molecular-foundations/membrane-equilibria-and-permeation/solubility-diffusion-permeation-of-nonelectrolytes.md)

## Proof depends on

- [Solubility–diffusion permeability and areal flux](../../biochemistry/molecular-foundations/membrane-equilibria-and-permeation/solubility-diffusion-permeation-of-nonelectrolytes.md)
- [Two-compartment amount budget](../../pharmacokinetics/two-compartment-pharmacokinetics/two-compartment-budget.md)

## Sources

- Wright State University, [BME 422 Engineering Biophysics, lectures 3–4](http://cecs.wright.edu/~dkender/bme422/Lecture_34Spring2012.pdf), “Fick Two Compartment Model” and “Two Compartment (Closed System Example)”: the amount equations with exchange in both directions.
- York University, [BPHS 4080, winter 2020, problem 3 and solution](https://www.yorku.ca/professor/cberge/wp-content/uploads/sites/754/2023/02/4080W20HW2SOLS.pdf): Fick flux through a fixed area, two finite stirred chambers and conservation of the tracer.
