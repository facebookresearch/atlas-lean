# Derivability in Hoare logic over an assertion proof system

Let `T` map each formula of a
first-order language `L` over `Var` to the proposition that it is provable in the assertion proof
system. Derivability of triples `{P} c {Q}` over unannotated commands is the least relation closed
under: the assignment axiom `{Q[E/V]} V := E {Q}` with capture-avoiding substitution; sequencing,
which combines `{P} c₁ {R}` and `{R} c₂ {Q}` to derive `{P} c₁; c₂ {Q}`; the conditional rule,
which combines `{P ∧ S} c₁ {Q}` and `{P ∧ ¬S} c₂ {Q}` to derive `{P} if S then c₁ else c₂ {Q}`;
the while rule from `{R ∧ S} body {R}` to `{R} while S do body {R ∧ ¬S}`; precondition
strengthening, from `T (P ⇒ P')` and `{P'} c {Q}` to `{P} c {Q}`; and postcondition weakening,
from `{P} c {Q'}` and `T (Q' ⇒ Q)` to `{P} c {Q}`. The consequence step is split into these two
separate rules, following Gordon, so the assignment case needs only precondition strengthening
and no reflexivity hypothesis on `T` is required.
See Mike Gordon, *Background reading on Hoare Logic*, §3.5,
<https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf>.
