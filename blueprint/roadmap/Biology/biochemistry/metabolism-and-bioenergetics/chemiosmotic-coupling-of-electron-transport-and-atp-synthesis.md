# Chemiosmotic coupling of electron transport and ATP synthesis

This node covers the chemiosmotic account of oxidative phosphorylation: electron transfer from NADH and FADH₂ to oxygen through the inner-membrane complexes moves protons out of the mitochondrial matrix, and ATP synthase makes ATP from ADP and phosphate as protons return. It is an empirical mechanism, not a mathematical statement; its breakdown into statements is described under Expansion.

**What the sources establish.** The synthesis of ATP in mitochondria depends on an electrochemical proton gradient across the inner membrane, created as electrons pass through complexes I, III and IV, which move protons from the matrix to the intermembrane space; complex II passes electrons from succinate to ubiquinone without pumping protons directly. Protons re-entering through ATP synthase turn its rotor, and three ATP are made per turn. An inner membrane impermeable to protons gives tight coupling; agents that let protons leak back uncouple electron transport from ATP synthesis. The number of protons per turn depends on the size of the rotor ring, which differs between organisms. With the proton numbers as stated parameters, the bookkeeping consequence is the [P/O ratio from proton stoichiometry](p-o-ratio-from-proton-stoichiometry.md).

## Depends on

- [P/O ratio](p-o-ratio.md)

## Proof depends on

None.

## Expansion

A source-faithful breakdown separates definitions and thermodynamic statements from measured mechanism:

1. A definition of the electrochemical potential difference of the proton across a membrane, with its electrical and pH parts, built on the electrochemical potential used for the [Nernst equation](../../../Chemistry/chemical-thermodynamics/galvanic-cells-and-the-nernst-equation/nernst-equation-for-a-cell-reaction.md) and for [membrane equilibria](../molecular-foundations/membrane-equilibria-and-permeation/README.md), with units and sign convention stated.
2. A thermodynamic bound, from a settling source, relating the number of protons returned per ATP, that potential difference and the [transformed Gibbs energy of ATP hydrolysis at stated concentrations](atp-hydrolysis-gibbs-energy-at-stated-concentrations.md), reversed for synthesis.
3. Proton stoichiometries of the complexes and of the rotor ring as measured parameters with their sources, entering the P/O pages as hypotheses, never derived.
4. Leak and uncoupling as a hypothesis or parameter of the P/O pages, rather than as a kinetic model.

No dynamical model of the gradient belongs here without a source that states it; the structural and rotary mechanism remains exposition.

## Sources

- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 5.2 "Electron Transport and Oxidative Phosphorylation", subsections "Chemiosmotic model", "Electron transport", "ATP synthase", "Tight coupling", "Proton pumping" and the complex I–IV subsections, <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/05%3A_Energy/5.2%3A_Electron_Transport_and_Oxidative_Phosphorylation>.
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section on the electron transport chain: complexes I, III and IV release 4, 4 and 2 protons per electron pair into the intermembrane space; complex II does not directly pump protons.
- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, Rice University (2018), Section 7.4 "Oxidative Phosphorylation", subsections "Electron Transport Chain" and "Chemiosmosis", <https://openstax.org/books/biology-2e/pages/7-4-oxidative-phosphorylation>.
- I. N. Watt, M. G. Montgomery, M. J. Runswick, A. G. W. Leslie and J. E. Walker, *Bioenergetic cost of making an adenosine triphosphate molecule in animal mitochondria*, Proceedings of the National Academy of Sciences of the USA 107 (2010) 16823–16827, <https://doi.org/10.1073/pnas.1011099107>: abstract (the proton-motive force coupled mechanically to ATP synthesis by rotating the central stalk) and "Bioenergetic Implications" (eight protons and three ATP per turn in animal mitochondria, larger rings elsewhere).
