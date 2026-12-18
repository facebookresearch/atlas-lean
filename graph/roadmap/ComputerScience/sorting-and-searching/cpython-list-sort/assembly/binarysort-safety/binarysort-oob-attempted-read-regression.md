# Binarysort oob attempted read regression

A raw-domain call whose declared range exceeds the store retains the
failed pivot-read attempt, including its actual one-cell extent.
