# Emptiness of Büchi automata

A Büchi automaton with finitely many states accepts some infinite word exactly when an accepting state is reachable from a start state and lies on a nonempty cycle, which reduces emptiness to reachability; a second decision procedure finds the strongly connected components with the Kosaraju–Sharir algorithm and counts its graph-search steps.

- [Symbol-forgetting transition graph of a Büchi automaton](step.md)
- [Lasso of a Büchi automaton](has-lasso.md)
- [Büchi acceptance condition](mem-language-iff.md)
- [Lassos give accepted ultimately periodic words](lasso-mem-language.md)
- [An accepted word yields a lasso](has-lasso-of-mem.md)
- [Lasso characterization of Büchi nonemptiness](language-nonempty-iff-has-lasso.md)
- [Nonempty Büchi languages contain ultimately periodic words](exists-lasso-word-of-nonempty.md)

## Reduction to graph reachability

- [Reachability by words is reachability in the transition graph](exists-m-tr-iff-refl-trans-gen.md)
- [Nonempty words and paths of positive length](exists-ne-nil-m-tr-iff-trans-gen.md)
- [The lasso condition in the transition graph](has-lasso-iff-reachable.md)

## Decision procedure

- [Finite set of start states](start-fin.md)
- [Lasso states of a finite Büchi automaton](lasso-states.md)
- [Lasso detection by finite reachability](has-lasso-iff-lasso-states-nonempty.md)
- [Büchi emptiness test](is-empty-b.md)
- [Correctness of the Büchi emptiness test](is-empty-b-iff.md)
- [Büchi emptiness via Kosaraju–Sharir](buchi-kosaraju-emptiness/README.md)
