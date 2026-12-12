# Sender transitions from committed

A commit leaves `.committed b` unchanged, an open
moves to `.opened b`, and an abort moves to `.aborted`.
