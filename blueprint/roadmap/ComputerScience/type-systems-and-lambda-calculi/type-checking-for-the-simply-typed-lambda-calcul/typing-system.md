# Typing System

Simultaneous checking and synthesis judgments specified by complete rule characterizations.
Contexts list the types of distinct de Bruijn variables; index zero denotes the most recently
bound variable. Extending by `A :: Γ` introduces a fresh binder and shifts outer indices,
representing named terms up to renaming of bound variables.
