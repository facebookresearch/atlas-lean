# Fair LTL satisfaction reduces to ordinary LTL implication

Let $T$ be a state-labelled transition system without terminal states, $A$ an LTL fairness assumption, and $\varphi$ an LTL formula. Universal satisfaction over fair initial paths is equivalent to ordinary universal satisfaction of the path implication:

$$
T\models_A\varphi\quad\Longleftrightarrow\quad T\models(A\Rightarrow\varphi).
$$

No realizability hypothesis is needed: if no fair initial path exists, both sides hold vacuously.

## Depends on

- [Fair initial paths and fair LTL satisfaction](fair-satisfaction.md)
- [Satisfaction by all initial runs](../../model-checking-for-linear-temporal-logic/models.md)
- [Implication in LTL](../../linear-temporal-logic/imp.md)

## Proof depends on

Expand pathwise implication on each initial run. An unfair run satisfies the implication regardless of the conclusion; on a fair run only the conclusion remains.

## Sources

- J.-P. Katoen, [*Model Checking*, Lecture 14: Fairness](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf), RWTH Aachen, 2019, slide 24, “Fair LTL Model Checking”.
