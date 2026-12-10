# Input Update

Exponentiated extended log scores: infinite loss gives zero weight. If all losses are
infinite, `normalize` selects a point mass, which also maximizes the identically `-∞` objective.
