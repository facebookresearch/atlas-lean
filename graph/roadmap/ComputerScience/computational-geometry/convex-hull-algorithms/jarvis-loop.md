# The gift-wrapping loop

Starting from $p_1$ with no previous point, each iteration
appends the next vertex selected by `jarvisNext`; the loop stops, returning the accumulated
vertices, as soon as the march returns to $p_1$. At most `fuel` wrapping steps run.
