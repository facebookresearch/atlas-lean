# Human-in-the-loop controller model

Let $X$ and $Y$ be disjoint finite sets of input and output variables, with input alphabet $\mathcal X = 2^X$ and output alphabet
$\mathcal Y = 2^Y$. A finite-state (Mealy) transducer is a tuple $M = (Q, q_0, \mathcal X, \mathcal Y, \rho, \delta)$ with a finite set
$Q$ of states, an initial state $q_0$, a transition function $\rho : Q \times \mathcal X \to Q$ and an output function
$\delta : Q \times \mathcal X \to \mathcal Y$; on an input word $x_0 x_1 \cdots$ its run is $q_0 q_1 \cdots$ with $q_{k+1} = \rho(q_k, x_k)$,
and it outputs $\delta(q_0, x_0)\, \delta(q_1, x_1) \cdots$. A labelling $F : Q \to \{\mathrm{true}, \mathrm{false}\}$ marks the
failure-prone states.

A human-in-the-loop controller consists of two finite-state transducers and a human operator. The auto-controller $AC$
reads the advised input alphabet $\mathcal X \times \{\mathrm{true}, \mathrm{false}\}$, an input letter together with the value of
a fresh Boolean variable $\mathit{auto}$, writes $\mathcal Y$, and carries a labelling $F$ of its failure-prone states. The
advisory controller $VC$ reads $\mathcal X$ and writes $\mathit{auto}$, whose value false asks the human to take over. The human
operator $HC$ has the same interface as $AC$ but need not be a transducer: its behaviour is an arbitrary relation $H$ between
infinite words over the advised input alphabet and infinite words over $\mathcal Y$, restricted only by explicitly stated
assumptions.

Let $x_0 x_1 \cdots$ be a word over $\mathcal X$ (the environmental inputs) and $a_0 a_1 \cdots$ a word of Booleans (the values of
the variable $\mathit{active}$; $a_k$ is true when the human is in control at step $k$). Run $VC$ and $AC$ in lockstep from their
initial states: at step $k$, $VC$ reads $x_k$ and outputs $\mathit{auto}_k$, and in the same step $AC$ reads the advised input
$(x_k, \mathit{auto}_k)$ and outputs $z_k \in \mathcal Y$; both transducers advance at every step, whoever is in control. The
controller *realizes* an output word $y_0 y_1 \cdots$ over $\mathcal Y$ on these inputs if there is a single word $h_0 h_1 \cdots$
over $\mathcal Y$ with $\big((x_0, \mathit{auto}_0)(x_1, \mathit{auto}_1) \cdots,\ h_0 h_1 \cdots\big) \in H$, the relation applying to
the whole advised input word including the steps at which the human is not in control, such that for every $k$, $y_k = h_k$
if $a_k$ is true and $y_k = z_k$ otherwise. One step is one transition, in which an input is read and an output written. The
labelling $F$ is part of the data and constrains no word.

Specifications are temporal properties of the input and output words (GR(1) formulas in the source's synthesis theorem); they
are not part of this definition, and no behavioural model of people beyond the relation $H$ is.

## Related topics

- [Interactive device state machines](../../../ComputerScience/program-logics-and-verification/interactive-device-state-machines.md)

## Sources

- W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop Control Systems*, TACAS 2014, §3.1 (finite-state transducers and failure-prone states) and §3.2 (agents as automata, p. 5). <https://sites.bu.edu/depend/files/2017/02/hilp-tacas14.pdf>
