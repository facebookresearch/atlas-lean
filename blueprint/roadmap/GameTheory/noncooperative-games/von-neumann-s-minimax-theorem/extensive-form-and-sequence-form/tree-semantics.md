# Tree Semantics

Behavior semantics on raw game trees: a map sending each tree and behavior profile to a
probability distribution on its terminal histories. At a leaf it is the point mass. At a chance
node, chance draws a child from its law; at a decision node, the acting player draws a choice
from their behavior strategy at that information set. Play then continues in the chosen child.
It applies to raw subtrees, which may omit global labels.
