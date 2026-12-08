# Policy

A policy maps a private history, the list of (signal, randomization draw) pairs observed so far
with the current one last, to accept (`true`) or reject (`false`). A private history records all
signals and independent uniform randomization draws. Past own actions are recoverable from the
policy and its history.
