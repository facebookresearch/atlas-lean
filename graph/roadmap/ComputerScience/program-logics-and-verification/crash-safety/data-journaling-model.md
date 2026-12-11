# Data Journaling Model

A data-journaling protocol on the asynchronous disk model, for a given journal (a list of
addresses): `run` executes the transaction's normal program (`transactionActions`) when the
transaction is `Available`, and fails otherwise; `recover` reads every journal address in order
(failing if a read fails), scans the records, and, when the journal has no repeated address and no
replayed home address lies in the journal, executes the home writes of every completed transaction
in scan order and syncs the result, failing otherwise; `crashThenRecover` relates a disk to every
result of one crash followed by a successful `recover`.
