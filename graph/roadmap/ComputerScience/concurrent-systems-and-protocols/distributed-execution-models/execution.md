# Execution

A finite execution on `n` processes for an ordered list of unicast messages. It consists
of one initial marker per process, one send per list entry, the corresponding receipts in the
same order, and one final marker per process. Entry `k` has its own send at position `n + k`.
