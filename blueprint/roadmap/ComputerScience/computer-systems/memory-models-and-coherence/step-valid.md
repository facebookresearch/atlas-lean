# Step Valid

An atomic MSI transaction following the epoch's local hits. A Modified
holder supplies its resulting private copy, otherwise memory supplies the data.
GetS updates memory and downgrades a snooped Modified holder; GetM invalidates
other copies without updating memory; PutM writes back the requester's resulting
copy. Shared evictions at the boundary are silent. A Shared GetS requester has
silently evicted its copy before issuing its load miss.
