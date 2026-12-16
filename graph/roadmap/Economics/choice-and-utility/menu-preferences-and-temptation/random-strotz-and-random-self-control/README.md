# Random Strotz and random self-control

In the self-control model of Gul and Pesendorfer a menu is valued by the best compromise between commitment utility $u$ and temptation $v$, net of the cost of resisting temptation; in a random Strotz model the agent's future self maximizes a randomly drawn utility and the current self values what that self picks. Any random mixture of self-control evaluations can be rewritten as a random Strotz evaluation, so commitment preferences alone cannot distinguish costly self-control from random self-indulgence.

## Idea

For a single self-control pair $(u, v)$, let the future self maximize $v + Au$ with $A$ uniform on $[0, 1]$. By the envelope theorem applied to $U(A) = \max_x (v + Au)$, $U(1) - U(0) = \int_0^1 \max_{B_{v+Au}(x)} u\, dA$, so the expected commitment utility of that choice equals the self-control value of the menu; mixing over $v$ extends the identity to random self-control.

## Statements

- [Every random self-control preference is a random Strotz preference](random-self-control-is-random-strotz.md)
- [Random self-control preferences have continuous-intensity random Strotz representations](random-gp-iff-continuous-intensity-random-strotz.md)
- [Random Strotz representations are unique up to ordinal equivalence](random-strotz-representation-is-unique.md)
- [More temptation averse if and only if the intensity of temptation is conditionally dominated](more-temptation-averse-iff-conditional-dominance.md)
- [Matching choices from menus make the random self-control preference more temptation averse](matching-choices-make-random-self-control-more-temptation-averse.md)

## Sources

- E. Dekel and B. L. Lipman, "Costly self-control and random self-indulgence", *Econometrica* 80(3) (2012), 1271–1302, <https://doi.org/10.3982/ECTA9280>.
