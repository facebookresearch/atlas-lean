# Scan

Scan journal records in order and return the completed transactions, in scan order, each with
its updates in payload order. A begin record for id `i` starts a new fragment, discarding any
unfinished one; a payload record for the current fragment's id appends its update; a commit record
for that id completes the fragment. Any other record (a payload or commit with another id or with no
fragment open, an `empty` block or home contents) discards the unfinished fragment.
