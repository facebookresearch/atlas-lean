# Learning the value of a compound cue

Rescorla–Wagner conditioning updates the strength of each cue present on a trial using the *same* prediction error. A previously learned cue can therefore block learning about a new cue even when both are paired with an outcome.

For finitely many cues let $x_i, V_i, \alpha_i, \beta, \lambda \in \mathbb{R}$ denote the cue indicators, pretrial associative strengths, cue saliences, outcome learning rate, and outcome magnitude (the absent-cue and zero-error clauses hold for arbitrary reals $x_i, \alpha_i, \beta$, while the two-cue clause keeps $\alpha_i, \beta \in [0, 1]$). For the elemental model without extra context or compound-specific cues, the simultaneous update is

$$
\delta=\lambda-\sum_j x_jV_j,\qquad V_i^{\rm new}=V_i+\alpha_i\beta x_i\delta.
$$

**Contrast.** Present just two cues $A,B$ with $\lambda=1$ and $\alpha_A\beta=\alpha_B\beta=1/4$. Starting at $(0,0)$ the first trial gives $(1/4,1/4)$. Starting at $(1,0)$, the same trial leaves both strengths unchanged. Perfect blocking here is a prediction at zero error, not a claim that finite pretraining must produce it. An absent cue does not update.

## Sources

- R. A. Rescorla and A. R. Wagner, “A theory of Pavlovian conditioning: variations in the effectiveness of reinforcement and nonreinforcement,” in *Classical Conditioning II: Current Research and Theory* (1972), pp. 64–99.
- D. S. Touretzky, [*The Rescorla-Wagner Learning Model*](https://www.cs.cmu.edu/afs/cs/academic/class/15883-f23/slides/conditioning-rw.pdf), lecture 5.1, slides 8–10 (simultaneous update) and 14 (blocking).
