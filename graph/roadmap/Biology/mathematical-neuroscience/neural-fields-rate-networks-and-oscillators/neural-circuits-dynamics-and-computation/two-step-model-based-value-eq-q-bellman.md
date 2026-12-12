# The model-based value is a Bellman backup

For transition weights $P$, model-free action
values $Q$ and an action $a$, the model-based value $Q_{\mathrm{MB}}(s_A, a)$
(`twoStepModelBasedValue`) is the undiscounted Q-form Bellman backup (`qBellman`) of $Q$ at
$(s_A, a)$ in the task's Markov decision process (`twoStepMDP`).

## Sources

- W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which defines the model-based values in terms of Bellman's equation.
