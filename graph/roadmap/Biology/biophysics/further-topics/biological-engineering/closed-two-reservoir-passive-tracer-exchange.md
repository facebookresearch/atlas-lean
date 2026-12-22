# Closed passive tracer exchange between two finite reservoirs

A barrier can pass solute without transporting solvent. In a closed two-reservoir model, the *same* transfer rate removes tracer from one side and adds it to the other. Equal transfer of amount does not mean equal rates of concentration change.

Let two well-mixed reservoirs have fixed volumes $V_1,V_2>0$ and nonnegative initial concentrations of a single inert, uncharged tracer. There is no reaction, binding, inflow or outflow, and no appreciable storage in the barrier. Assume a fixed area $a>0$, the same partition coefficient at both faces, and a constant permeability $P$. For $P>0$ take the linear slab flux law; $P=0$ denotes a separate, impermeable boundary case. Define $G=aP$, in volume per time.

With positive direction from reservoir 1 to reservoir 2, the areal flux is $J=P(c_1-c_2)$, in amount per area per time. The *total* transfer rate is $aJ=G(c_1-c_2)$, in amount per time. A trajectory consists of differentiable concentrations on $t\ge0$ (right derivatives at zero) with the prescribed initial values and

$$
V_1 c_1'=-G(c_1-c_2),\qquad V_2 c_2'=G(c_1-c_2).
$$

This model does not treat either finite reservoir as a perfect sink.

## Depends on

- [Solubility–diffusion permeability and areal flux](../../../biochemistry/molecular-foundations/membrane-equilibria-and-permeation/solubility-diffusion-permeation-of-nonelectrolytes.md)

## Proof depends on

- [Solubility–diffusion permeability and areal flux](../../../biochemistry/molecular-foundations/membrane-equilibria-and-permeation/solubility-diffusion-permeation-of-nonelectrolytes.md)

## Sources

- Wright State University, [BME 422 Engineering Biophysics, lectures 3–4](http://cecs.wright.edu/~dkender/bme422/Lecture_34Spring2012.pdf), “Fick Two Compartment Model” and “Two Compartment (Closed System Example)”: the amount equations with exchange in both directions.
- York University, [BPHS 4080, winter 2020, problem 3 and solution](https://www.yorku.ca/professor/cberge/wp-content/uploads/sites/754/2023/02/4080W20HW2SOLS.pdf): Fick flux through a fixed area, two finite stirred chambers and conservation of the tracer.
