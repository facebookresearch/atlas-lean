# Reinforcement-learning models of choice

Computational models of choice in which values of actions are learned from rewards. Model-free learners cache action values updated by reward prediction errors; model-based learners compute values by planning with a learned transition model. Hybrid models mix the two with a weight that indexes the degree of goal-directed control and is estimated from behavior in sequential decision tasks.

## The two-step task

On each trial $t$ an agent chooses an action $a_{1,t}$ in the first-stage state $s_A$, moves to one of two second-stage states $s_B, s_C$ according to transition probabilities $P(s' \mid s_A, a)$, chooses an action $a_{2,t}$ there, and receives reward $r_{2,t}$ (the first-stage reward $r_{1,t}$ is $0$). Second-stage reward probabilities drift slowly.

- [States of the two-step task](two-step-state.md)
- [Actions of the two-step task](two-step-action.md)
- [The two-step task as a Markov decision process](two-step-mdp.md)

## Model-free learner

The values $Q_{\mathrm{MF}}(s, a)$ are updated by [SARSA($\lambda$)](../../../../../ComputerScience/machine-learning/reinforcement-learning/stochastic-approximation-and-q-learning/stochastic-approximation-and-temporal-difference/sarsa-lambda-trial.md) with learning rate $\alpha$, trace decay $\lambda$ and eligibility traces reset to $0$ at each trial.

- [Prediction errors of a trial of the two-step task](sarsa-lambda-errors-two-step.md)
- [Action values after a trial of the two-step task](sarsa-lambda-trial-two-step.md)

## Model-based learner

Second-stage values coincide with model-free ones, and first-stage values are computed by the [Bellman equation](../two-step-model-based-value-eq-q-bellman.md).

- [Model-based first-stage value in the two-step task](two-step-model-based-value.md)

## Hybrid choice rule

First-stage values are mixed with weight $w \in [0,1]$, and choices at both stages follow the softmax rule with inverse temperature $\beta$.

- [Hybrid action values in the two-step task](two-step-net-value.md)
- [Hybrid softmax choice rule in the two-step task](two-step-choice-prob.md)
- [Greedy choice in the two-step task at a large inverse temperature](tendsto-two-step-choice-prob-at-top.md)
- [Uniform choice in the two-step task at a small inverse temperature](tendsto-two-step-choice-prob-nhds-zero.md)

## Comparison of the learners

The model-free learner caches values and needs repeated experience to propagate a change in second-stage reward back to the first stage, at a rate set by $\alpha$ and $\lambda$. The model-based learner propagates such changes immediately through the transition model, which helps only if second-stage values differ enough and change fast enough for the first-stage choice to matter; with probabilistic transitions and slowly drifting rewards confined to $[0.25, 0.75]$ these conditions fail, which is why $w$ barely affects earnings. Fitting $(\alpha, \beta, \lambda, w)$ by maximum likelihood to choices yields $w$ as a behavioral index of model-based control.

## Remarks

The source's claims beyond the statement above. In the original task, the reward probabilities drift independently. Each proposed increment is Gaussian with mean $0$ and standard deviation $0.025$. The walk is reflected at $0.25$ and $0.75$, so its reward probabilities stay in $[0.25,0.75]$ (Kool, Cushman and Gershman, 2016, [Methods, original task design](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1005090#sec005)). In their simulations, the slope of reward rate against the weight on model-based choice stayed near zero at all the learning rates and inverse temperatures they tested ([Methods, original-task simulation, Fig. 3A](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1005090#sec007)). The second-stage options had similar reward probabilities, and those probabilities drifted too slowly for quicker adaptation to help. Planning at the first stage also mattered less because transitions sometimes led to the less likely state and because there was another choice at the second stage. A single noisy reward told the learner little about the value of an option ([Methods, summary of the five factors](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1005090#sec018)). The authors report that the joint effect of their task changes was greater than the sum of their separate effects. In that series of simulations, the trade-off between planning and reward was reliable only when all five changes were in place ([Discussion](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1005090#sec028)).

## Sources

- W. Kool, F. A. Cushman, S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016) e1005090, Methods (model-free strategy, model-based strategy, decision rule, simulation of the accuracy–demand trade-off), <https://doi.org/10.1371/journal.pcbi.1005090> (PMC5001643).
- N. D. Daw, S. J. Gershman, B. Seymour, P. Dayan, R. J. Dolan, "Model-based influences on humans' choices and striatal prediction errors", Neuron 69 (2011) 1204–1215.
