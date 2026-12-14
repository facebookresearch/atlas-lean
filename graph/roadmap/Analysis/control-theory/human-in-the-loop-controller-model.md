# Human-in-the-loop controller model

Let $X$ and $Y$ be finite sets indexing the input and output variables; the two families are kept apart even when the index sets
coincide. An input valuation is a map $X \to \{\mathrm{true}, \mathrm{false}\}$ and an output valuation a map
$Y \to \{\mathrm{true}, \mathrm{false}\}$; each stands for the set of variables where it is true, so the input and output alphabets are
$\mathcal X = 2^X$ and $\mathcal Y = 2^Y$. An advised input is a pair $(x, a)$ of an input valuation $x$ and a Boolean $a$, the value of a
fresh variable $\mathit{auto}$. A finite-state (Mealy) transducer with state set $Q$, input alphabet $I$ and output alphabet $O$ is a start
state $q_0 \in Q$ and a step map $Q \times I \to Q \times O$ giving the successor state and the output letter; one step is one
transition, in which an input is read and an output written.

The machine part of a human-in-the-loop controller consists of

- an auto-controller $AC$, a transducer with a finite state set $Q_{AC}$ that reads advised inputs and writes output valuations;
- an advisory controller $VC$, a transducer with a finite state set $Q_{VC}$ that reads input valuations and writes a Boolean, the value
  of $\mathit{auto}$, whose value false requests that the human take over;
- a labelling $F : Q_{AC} \to \{\mathrm{true}, \mathrm{false}\}$ that marks the failure-prone states of $AC$.

On an input stream $x_0 x_1 \cdots$ both transducers start in their start states. At step $n$, $VC$ reads $x_n$ in its current state and
writes $a_n$; $AC$ reads the advised input $(x_n, a_n)$ in its current state and writes the output valuation $o_n$; both move to their
successor states. Both transducers advance at every step, whoever is in control, and the labelling $F$ restricts no run.

A human operator $HC$ is given by an arbitrary relation between streams of advised inputs and streams of output valuations: it may relate
an input stream to many output streams or to none, and it need not be causal or deterministic. Let $\mathit{active}_0\, \mathit{active}_1
\cdots$ be a Boolean stream recording whether the human is in control, with no constraint relating it to the advisories. The controller with the human $HC$ *realizes* the output stream
$y_0 y_1 \cdots$ on the input stream $x_0 x_1 \cdots$ and the stream $\mathit{active}$ if there is a stream $h_0 h_1 \cdots$ of output
valuations, related by $HC$ to the stream of advised inputs $(x_0, a_0) (x_1, a_1) \cdots$, such that for every $n$

$$y_n = \begin{cases} h_n & \text{if } \mathit{active}_n \text{ is true}, \\ o_n & \text{otherwise}. \end{cases}$$

The relation $HC$ applies to the whole stream $h$, including the steps at which its output is not selected.

## Related topics

- [Interactive device state machines](../../ComputerScience/program-logics-and-verification/interactive-device-state-machines.md): finite labelled transition systems with a display observation for each state.

## Sources

- W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop Control Systems*, TACAS 2014, §3.1 (finite-state transducers and failure-prone states) and §3.2 (agents as automata). <https://sites.bu.edu/depend/files/2017/02/hilp-tacas14.pdf>
