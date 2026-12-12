# Epistemic planning

Planning in dynamic epistemic logic, where states are pointed Kripke models, actions are event models with pre- and postconditions, and goals are epistemic formulas, and the undecidability of plan existence already for tiny fixed repertoires.

- [The epistemic planning problem](epistemic-planning-problem.md)
- [From Minsky's machine to Smith's halting pattern](smith-halting-encoding.md)
- [Fixed-pattern reachability in Smith's cellular automaton is undecidable](smith-pattern-reachability.md)
- [Finite linear epistemic states for cellular configurations](finite-linear-state-encoding.md)
- [A modal formula for a cell word](modal-cell-word-formula.md)
- [Recognizing Smith's halting word on a finite chain](halting-word-on-a-finite-chain.md)
- [An epistemic action for a cellular transition rule](cellular-transition-action.md)
- [The first cellular update from the prescribed input state](first-update-from-the-prescribed-input.md)
- [One product update simulates one cellular step](one-step-cellular-simulation.md)
- [Fixed-action reachability on finite linear epistemic states is undecidable](finite-linear-fixed-action-reachability.md)
- [One fixed action suffices for undecidable planning over finite S5 models](one-action-finite-s5-undecidability.md)
- [Epistemic planning over automatic S5 models is undecidable with one public action](epistemic-planning-over-automatic-models.md)
- [Attention models and attention planning tasks](attention-models-and-attention-planning-tasks.md)
- [Epistemic planning under b-commutativity](epistemic-planning-under-b-commutativity.md)
- [Epistemic planning under b-commutativity is undecidable for three or more agents](planning-under-b-commutativity-undecidable.md)
- [Plan existence with attention actions is undecidable, already for actions with trivial questions](plan-existence-with-attention-actions.md)

The one-action reduction searches the entire chain with dual common knowledge. In a second version, two additional fixed actions shift the cell symbols left or right, so the halting word can be tested at the actual world. These shifts transport the word test and commute with the cellular update up to isomorphism. With a finite linear initial state, six propositions, three fixed actions and the fixed common-knowledge-free word test, plan existence is still undecidable (Lê Cong, Pinchinat and Schwarzentruber, [IJCAI 2018, §5.1, Lemmas 1–2, Theorem 5 and Corollary 3](https://www.ijcai.org/proceedings/2018/0664.pdf#page=6)).
