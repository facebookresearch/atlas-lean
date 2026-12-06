# Emptied By

A statement `S` is *emptied by deletion* when deleting the assignments to `A` turns it
into `skip` although it was not `skip` already. Only such deletion-caused emptiness lets a
sequential composition drop a side; pre-existing `skip` operands are preserved as-is.
