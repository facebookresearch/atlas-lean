# MSLogic Semantics

The semantics of the logic MS for region variables in `V` and nominals in `N`: how terms
denote regions of a model (`denote`), when formulas hold (`holds`), and which formulas are
satisfiable in a model based on a metric space (`satisfiable`). Variables denote their assigned
regions, nominals their singletons, complements and intersections are set operations, and each
distance operator collects the points with a witness in the region at a distance meeting its
bounds, both annulus bounds on the same witness; inclusion atoms hold exactly for included
regions, and negation and conjunction are Boolean.
