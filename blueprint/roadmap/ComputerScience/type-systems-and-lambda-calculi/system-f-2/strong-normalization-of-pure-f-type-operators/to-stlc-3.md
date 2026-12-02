# Type operators as simply typed terms

Variables, operator abstraction and operator
application translate to themselves; an arrow type applies the image of the arrow to both sides;
a universal type `∀ X : κ. B` becomes the redex `(λ X. B) d` with `d` the closed inhabitant of the
translated `κ`.
