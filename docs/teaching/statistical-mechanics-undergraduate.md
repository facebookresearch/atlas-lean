# Statistical mechanics: from microstates to one interacting bond

Why can the same pair of sites have a definite energy in one experiment and a fluctuating energy in another? The underlying configurations can be identical. What changes is which configurations receive probability and with what weights: isolate the system at a specified energy, or let it exchange energy with a reservoir at a specified temperature.

This upper-division route assumes finite probability (normalization, mean and variance), counting subsets, and single-variable differentiation. The systems are in equilibrium; the sites are labeled and their energy levels do not change with temperature. No field quantization, perturbative running, or prior knowledge of lattice phase transitions is needed. The level and order follow [MIT 8.044, *Notes on the Canonical Ensemble*](https://ocw.mit.edu/courses/8-044-statistical-physics-i-spring-2013/7fa3fb4237d0d00d5603ae4ea8f02236_MIT8_044S13_Canonical.pdf) and [Tong, *Statistical Physics*, chapter 1](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html).

## 1. Specify what is fixed before you count

Start with three labeled sites, each in a ground state or an excited state separated by a gap $\epsilon>0$. A microstate is the list of all three occupations; a macrostate here records only their total energy. The eight lists are not eight energy levels. Work through the [multiplicity of a two-level energy shell](../../blueprint/roadmap/StatisticalMechanics/spin-models/binomial-spin-shell.md). If an isolated system has energy $\epsilon$, just three lists are accessible. The microcanonical postulate assigns probability $1/3$ to each, not equal probability to each possible **energy**.

The [finite shell law](../../blueprint/roadmap/StatisticalMechanics/spin-models/finite-microcanonical-shell-law.md) specifies the probability on every configuration, including those outside the shell. For a nonempty shell of size $\Omega$, its entropy is $k_B\log\Omega$. Why a logarithm? If two systems have their energies fixed **separately** and every pair of allowed states is possible, the counts multiply, so the entropies add. Fixing only their *total* energy instead permits different energy splits; their counts must be summed. [Tong, §§1.2–1.2.1, equations (1.1)–(1.4)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2).

## 2. Replace the fixed energy by a heat bath

Keep the particle number and external parameters fixed. Put the small system in weak thermal contact with a much larger reservoir, with fixed energy for the **combined** isolated whole. If the subsystem is in a particular microstate $x$, the reservoir must supply a state of energy $E_{\rm tot}-E_x$. The probability of $x$ is proportional to that reservoir multiplicity. Neglect interaction energy in the energy balance, and suppose the bath entropy has nearly constant slope $1/T$ over the relevant energy exchange. Its first-order change is $-E_x/T$, giving the Boltzmann weight $e^{-\beta E_x}$ with $\beta=1/(k_BT)$. This is a reservoir approximation, not an identity for every finite bath. [MIT 8.044, pp. 1–3](https://ocw.mit.edu/courses/8-044-statistical-physics-i-spring-2013/7fa3fb4237d0d00d5603ae4ea8f02236_MIT8_044S13_Canonical.pdf#page=1).

For the resulting [finite canonical distribution](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/is-canonical.md), sum over **microstates** to normalize. If you group by energy level $e$, its multiplicity appears once:

$$
Z=\sum_x e^{-\beta E_x}=\sum_e\Omega(e)e^{-\beta e},\qquad
p(x)=\frac{e^{-\beta E_x}}{Z},\qquad P(E=e)=\frac{\Omega(e)e^{-\beta e}}{Z}.
$$

Thus states of the same energy have equal probabilities, but a level can be likely because many states realize it. [Tong, §1.3.1, equations (1.20)–(1.22)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS1).

## 3. Read observables from the normalizer

Average an observable $A$ as $\langle A\rangle=\sum_xp(x)A(x)$. Differentiating each fixed energy's weight brings down $-E_x$; dividing by $Z$ turns that sum into a mean. A second derivative subtracts the square of the mean:

$$
U=\langle E\rangle=-\partial_\beta\log Z,\qquad \partial_\beta^2\log Z=\langle E^2\rangle-U^2=\operatorname{Var}(E).
$$

Follow the [log-derivative proof](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/deriv-log-partition-function.md) to the [heat-capacity identity](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/heat-capacity-eq-neg-mul-deriv-mean-ener.md): at fixed external parameters, $C=dU/dT=\operatorname{Var}(E)/(k_BT^2)$. The [Gibbs entropy](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/entropy-eq-mul-shannon-entropy.md) is $-k_B\sum_x p(x)\log p(x)$ with the zero-probability term set to zero. It recovers $k_B\log\Omega$ on a uniform shell. Substituting the canonical weights gives $S=k_B(\log Z+\beta U)$ and hence the [Helmholtz free energy](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy.md) $F=U-TS=-k_BT\log Z$. The identities are exact for this finite model. [Tong, §§1.3.2–1.3.4](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS2); [MIT 8.044, p. 4](https://ocw.mit.edu/courses/8-044-statistical-physics-i-spring-2013/7fa3fb4237d0d00d5603ae4ea8f02236_MIT8_044S13_Canonical.pdf#page=4).

## 4. Contrast: noninteracting sites

If every pair $(a,b)$ is allowed and $E(a,b)=E_A(a)+E_B(b)$, each joint weight is a product. The double sum separates, so [partition functions multiply](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function-combined-energy.md), and the canonical probabilities factor. For $N$ labeled sites with energies $0,\epsilon$, write $q=e^{-\beta\epsilon}$. Each site contributes $1+q$, so $Z_N=(1+q)^N$. Expanding the power gives exactly the shell multiplicities from step 1. At $q=1/3$, the excited state has weight $1/3$ but probability $q/(1+q)=1/4$: compare the [worked two-level system](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/two-level-energy-worked-example.md). [Tong, §1.3.1, equation (1.23)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS1); [§1.3.2, “The Two State System Revisited”](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSSx2).

**Try the two steps separately.** Use the [integer shell-count algorithm](../../blueprint/roadmap/StatisticalMechanics/spin-models/two-level-shell-counts.md) to get the three-site counts $(1,3,3,1)$. Then use [canonical reweighting of an energy histogram](../../blueprint/roadmap/StatisticalMechanics/spin-models/canonical-energy-histogram.md) to get the normalizer $1+3q+3q^2+q^3$. The same reweighting works for the interacting pair below; only the labels, energies and counts change.

## 5. Worked capstone: turn on one bond

Read [Canonical energy of one Ising bond](../../blueprint/roadmap/StatisticalMechanics/spin-models/one-bond-canonical-energy.md). Use its four-row table twice: sum the weights for $Z$, then weight the energy column for $U$. Check the answer by differentiating $\log Z$ at **fixed** $J$. Two aligned configurations have energy $-J$ and two anti-aligned ones have energy $+J$. Their weights give $Z=4\cosh(\beta J)$ and $U=-J\tanh(\beta J)$: the energy tends to zero at high temperature and to $-J$ at low temperature. It is the energy of the pair, not the energy per site.

Here symmetry gives each individual spin equal probabilities for its two signs, yet the pair is not independent: $P(s_1=s_2)=1/(1+e^{-2\beta J})>1/2$. Turning the bond off ($J=0$, still zero field) gives four equal weights, $Z=2\cdot2=4$ and $U=0$ at every positive temperature. This is where the product rule works again. [Tong, §5.2, equations (5.192)–(5.193)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S5.html#SS2).

**What is proved, and what is modeled?** The two teaching articles on shell counting and the open bond are planned articles with paper-and-pencil derivations, not new Lean proofs. The linked product and derivative identities are already proved in Atlas. The [Ising–canonical bridge](../../blueprint/roadmap/StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/bridges-between-the-statmech-ising-model-and-phy/ising-z-eq-mathematical-partition-functi.md) proves agreement with the counting-measure ensemble for the unit-coupling Hamiltonian. At zero field the capstone scales that energy by $J$. Choosing an equilibrium ensemble and using spins to model a material are physical assumptions, not consequences of those proofs.

## Final bridge: what can change in infinite volume?

The positive finite sum for the pair has a real-analytic logarithm for every $T>0$. Its changing alignment probability is smooth; it is not a phase transition. For a sequence of regions $\Lambda$ growing in a specified lattice, the relevant question is instead whether the **free energy per site** $-k_BT\log Z_\Lambda/|\Lambda|$ has a limit and whether that limit is nonanalytic. Finite-volume analyticity alone neither guarantees analyticity of the limit nor proves a transition. Dimension, couplings, field and the limiting procedure matter.

As a model-specific next reading, the [hypercubic Ising phase-transition theorem](../../blueprint/roadmap/StatisticalMechanics/gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/ising-phase-transition-of-two-le.md) concerns spontaneous magnetization for $d\geq2$, not a singularity of the two-spin sum. It makes no assertion at the critical inverse temperature itself. [Tong, §5.2.3, finite sums and the thermodynamic limit](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S5.html#SS2.SSS3). The research graph starts here, after the finite calculation.
