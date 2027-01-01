# Single-cue error correction by zero-discount TD(0)

Consider tabular TD(0) with discount $\gamma=0$ and constant step size $0<\alpha\le 1$. Fix a nonterminal state $s$ and suppose the reward on every transition out of $s$ is the same real number $\lambda$. Write $v_n$ for the entry $V(s)$ after $n$ updates of that entry, starting with its initial value $v_0$.

Each time the entry is updated, the result is the single-cue error-correction update

$$
v_{n+1}=v_n+\alpha(\lambda-v_n).
$$

The comparison is with one trial of the Rescorla–Wagner rule with a single cue present (feature $1$), associative strength $v_n$ and effective step size $\alpha$. The trial target is the reward $R_{t+1}$ following the visit $S_t=s$. Here $\lambda$ denotes that target, not the trace decay parameter of TD(0), which is zero.

## Depends on

- [One step of tabular TD(0)](tabular-td-update.md)
- [Simultaneous Update](../../../../../Biology/mathematical-neuroscience/part-02/part-04/brain-and-cognitive-science/learning-and-memory/simultaneous-update.md)
- [Prediction Error](../../../../../Biology/mathematical-neuroscience/part-02/part-04/brain-and-cognitive-science/learning-and-memory/prediction-error.md)

## Related topics

- [Single-cue error-correction convergence](../../../../../Analysis/sequences-and-series/convergence/single-cue-error-correction-convergence/README.md)

## Sources

- R. S. Sutton and A. G. Barto, [*Reinforcement Learning: An Introduction*](http://incompleteideas.net/book/RLbook2020.pdf), second edition, MIT Press, 2018, authors' 2020 PDF: §6.1, p. 120, equation (6.2) and the tabular TD(0) algorithm (table entry and step size); §12.2, p. 294 (zero trace decay); §14.2.2, pp. 347–348, equations (14.1)–(14.3) (cue indicators, strength and trial update); §14.2.3, p. 350, equations (14.4)–(14.6) and the paragraph following (zero-discount reduction and target indexing), here for one present cue and a fixed target.
