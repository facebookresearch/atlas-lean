# Phrases

Full phrase occurrences in text order, with repetitions. Every input letter of `t`, including
any separator, is lifted away from the fresh bottom used to pad both ends. For `w > 1`, each
phrase runs from an accepted length-`w` window start through the end of the next one, even if
those windows overlap. Every occurrence of the all-bottom window is accepted.
