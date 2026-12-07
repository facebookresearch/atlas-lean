# Routing protocols

A synchronous round for a fixed destination, using only the previous round's advertisements.
An estimate is masked by `⊤` precisely when the sender routes through the receiver. With no
retained advertisements, this models both split-horizon omission and poison reverse. A finite
new route chooses any adjacent neighbor attaining the minimum; infinite routes and the
destination have no next hop. Old next hops may refer to links that have just failed.
